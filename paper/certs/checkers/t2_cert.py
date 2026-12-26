"""Check an equal-exponent certificate (t2-method-1.md, Theorem S).

A certificate for an odd prime r claims: no odd perfect number has every
non-special prime to the power r - 1. This file checks one given
certificate by exact integer arithmetic and the standard library only.
It finds nothing: every factor, prime and witness is read from the
certificate and checked. Conditions are numbered as on the page.

Run as `~/venv/pt/bin/python -I t2_cert.py -c t2-certs/beta1-hand.json`.
Exit 0: the certificate holds. Exit 1: a condition fails. Exit 2: the
file breaks its format; a number that is not a whole number (13.0,
1e5, NaN, Infinity) breaks it wherever it stands in the file.
"""
# Standard Library
import argparse
import json
import sys
from math import gcd

SMALL = 10**6  # below it a prime is checked by trial division


class Refused(Exception):
    """A condition of Theorem S that the certificate does not meet."""


class Malformed(Exception):
    """A certificate that breaks its format."""


def as_int(x, name, lo):
    if isinstance(x, bool) or not isinstance(x, int) or x < lo:
        raise Malformed('%s is not an integer >= %d: %r' % (name, lo, x))
    return x


def no_such_number(text):
    """Refuse a JSON number written with a point or an exponent, and
    NaN and the infinities: Python would read them as floats, and a
    float equal to a whole number is then computed with in 53 bits."""
    raise Malformed('not a whole number: %s' % text)


def load(infile):
    """The certificate in a JSON file, every number a Python integer."""
    with open(infile, encoding='utf-8') as f:
        return json.load(f, parse_float=no_such_number,
                         parse_constant=no_such_number)


def phi(r, q):
    """1 + q + ... + q^(r-1), by Horner's rule."""
    out = 1
    for _ in range(r - 1):
        out = out * q + 1
    return out


def trial_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def check_prime(n, certs, depth=0):
    """Condition P: n is prime, by trial division or Pocklington's theorem.

    A certificate certs[str(n)] is {'n', 'F': [[p, e], ...], 'a': {p: a},
    'sub': {p: cert}}: F divides n - 1, F * F >= n, and for each prime p
    of F, a^(n-1) = 1 (mod n) and gcd(a^((n-1)/p) - 1, n) = 1.
    """
    as_int(n, 'a prime', 2)
    if depth > 100:
        raise Malformed('certificate nested too deep')
    if n < SMALL:
        if not trial_prime(n):
            raise Refused('P: %d is not prime' % n)
        return
    cert = certs.get(str(n)) if isinstance(certs, dict) else None
    if not isinstance(cert, dict) or cert.get('n') != n:
        raise Refused('P: no certificate for %d' % n)
    part = 1
    for item in cert.get('F') or []:
        p, e = as_int(item[0], 'p', 2), as_int(item[1], 'e', 1)
        check_prime(p, cert.get('sub') or {}, depth + 1)
        a = as_int((cert.get('a') or {}).get(str(p)), 'witness', 2)
        if a >= n or pow(a, n - 1, n) != 1:
            raise Refused('P: witness %d fails Fermat for %d' % (a, n))
        if gcd(pow(a, (n - 1) // p, n) - 1, n) != 1:
            raise Refused('P: witness %d fails for p = %d of %d' % (a, p, n))
        part *= p**e
    if (n - 1) % part or part * part < n:
        raise Refused('P: factored part of %d - 1 is too small' % n)


def kth_root(m, k):
    """The integer part of the k-th root of m >= 1."""
    lo, hi = 1, 1 << (m.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid**k <= m:
            lo = mid
        else:
            hi = mid - 1
    return lo


def is_perfect_power(m):
    return any(kth_root(m, k)**k == m for k in range(2, m.bit_length() + 1))


def check_two_primes(m, witness):
    """Condition W: m has at least two different prime factors."""
    a = as_int(witness, 'a Fermat witness', 2)
    if a >= m:
        raise Malformed('witness %d is not below %d' % (a, m))
    if pow(a, m - 1, m) == 1:
        raise Refused('W: %d does not show %d composite' % (a, m))
    if is_perfect_power(m):
        raise Refused('W: %d is a perfect power' % m)


def check_steps(r, case, certs):
    """Conditions S1 to S3; return the parents of the case, in order."""
    special = case.get('special')
    parents = []
    for step in case.get('steps') or []:
        q = as_int(step.get('parent'), 'a parent', 2)
        why = step.get('from')
        check_prime(q, certs)
        if special is not None and q == special:
            raise Refused('S3: the special prime %d is used as a parent' % q)
        if why == 'r':
            ok = q == r
        elif why == 'half':
            ok = special is not None and ((special + 1) // 2) % q == 0
        elif isinstance(why, dict):
            x = as_int(why.get('phi_of'), 'the q of a phi_of', 2)
            ok = x in parents and phi(r, x) % q == 0
        else:
            ok = False
        if not ok:
            raise Refused('S2: %d is not shown to divide N (%r)' % (q, why))
        if q in parents:
            raise Malformed('parent %d appears twice' % q)
        parents.append(q)
    return parents


def check_counted(r, case, parents):
    """Conditions C1 to C4; return the count the case reaches."""
    special = case.get('special')
    total, seen = 0, []
    for item in case.get('counted') or []:
        m = as_int(item.get('m'), 'a counted number', 2)
        of = item.get('of')
        if of == 'parent':
            ok = m in parents and m % r == 1
        else:
            as_int(of, 'the q a counted number is of', 2)
            ok = of in parents and phi(r, of) % m == 0 and m % r != 0
        if not ok:
            raise Refused('C1: %d is not a counted number (of %r)' % (m, of))
        count = as_int(item.get('count', 1), 'a count', 1)
        if count == 2:
            check_two_primes(m, item.get('witness'))
        elif count != 1:
            raise Malformed('count of %d is %r' % (m, count))
        for other in seen:
            if gcd(m, other) != 1:
                raise Refused('C3: %d and %d share a factor' % (m, other))
        seen.append(m)
        total += count
    coprime = special is not None and all(gcd(m, special) == 1 for m in seen)
    need = r if coprime else r + 1
    if total < need:
        raise Refused('C4: case special = %r counts %d, needs %d'
                      % (special, total, need))
    return total


def check_certificate(cert):
    """Theorem S's conditions on a whole certificate; return a report."""
    if not isinstance(cert, dict) or not isinstance(cert.get('cases'), list):
        raise Malformed('a certificate is a map with a list of cases')
    r = as_int(cert.get('r'), 'r', 3)
    certs = cert.get('primes') or {}
    if r % 2 == 0 or not trial_prime(r):
        raise Refused('R: r = %d is not an odd prime' % r)
    report = []
    if r % 4 == 1:
        if cert.get('cited_r_not_special') is not True:
            raise Refused('R: r = 1 mod 4 needs the cited fact on r')
        report.append('rests on a citation: the special prime is not r')
    mains = [c for c in cert['cases'] if c.get('special') is None]
    if len(mains) != 1:
        raise Refused('E: exactly one main case is needed')
    specials = []
    for case in cert['cases']:
        special = case.get('special')
        if special is not None:
            as_int(special, 'a special prime', 3)
            if special % 2 == 0 or special in specials:
                raise Malformed('special prime %r is even or repeated'
                                % special)
            specials.append(special)
        parents = check_steps(r, case, certs)
        total = check_counted(r, case, parents)
        report.append('case special = %s: %d parents, count %d'
                      % (special, len(parents), total))
        if special is None:
            owed = [q for q in parents if q % 4 == 1 and q != r]
    missing = [q for q in owed if q not in specials]
    if missing:
        raise Refused('E: no case for special prime in %r' % missing)
    return report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('-c', '--cert', required=True,
                    help='the certificate, a JSON file')
    args = ap.parse_args(argv)
    try:
        cert = load(args.cert)
        report = check_certificate(cert)
    except Refused as err:
        print('REFUSED %s' % err)
        return 1
    except (Malformed, ValueError, TypeError, KeyError, IndexError) as err:
        print('MALFORMED %s' % err)
        return 2
    print('\n'.join(report))
    print('HOLDS r = %d: no odd perfect number has every non-special '
          'prime to the power %d' % (cert['r'], cert['r'] - 1))
    return 0


if __name__ == '__main__':
    sys.exit(main())
