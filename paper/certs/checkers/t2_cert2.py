"""A second checker of an equal-exponent certificate (t2-method-1.md,
Theorem S), on other integers than the first.

t2_cert.py and the search hold every number as a Python integer. This
file holds every number of a certificate as a decimal of libmpdec, the
C library behind Python's `decimal` module, in a context that raises on
any rounding: an operation is exact or the check stops. It imports
no project modules and shares no code with t2_cert.py. Python's own
integers appear only as list positions and the count of nested proofs.
It finds nothing: starting from each case's parents and following their
recursive primality premises, every factor, prime and witness used by
the proof is read from the certificate and checked (surplus stored
records not reached from case parents are not visited). Conditions
carry the page's letters.

Stricter than t2_cert.py on the form of a file, never on a condition:
a number written with a fraction or an exponent, a key that appears
twice, an `of` or `phi_of` that is not a whole number, and an r of
10^6 or more are refused as malformed.

Run as `/usr/bin/python3 -I t2_cert2.py -c cert.json`. Exit 0: the
certificate holds. Exit 1: a condition fails. Exit 2: the file breaks
its format, or holds a number too large for exact arithmetic here.
Exit 3: this Python's `decimal` is not libmpdec.
"""
# Standard Library
import argparse
import decimal
import json
import sys
from decimal import Decimal

DIGITS = 200000  # the longest number any step may form
ZERO, ONE, TWO, FOUR, TEN = (Decimal(n) for n in (0, 1, 2, 4, 10))
SMALL = Decimal(10**6)  # below it a prime is checked by trial division
DEEPEST = 100  # nested primality proofs


class Refused(Exception):
    """A condition of Theorem S that the certificate does not meet."""


class Malformed(Exception):
    """A certificate that breaks its format."""


def library():
    """The version of libmpdec behind `decimal`, or None unless the
    classes this file computes with are those of the C module
    `_decimal`. Python falls back to the pure module `_pydecimal` when
    the C module is missing; that one computes with Python's integers
    and carries a version string of its own, so the string alone does
    not tell the two apart."""
    try:
        import _decimal
    except ImportError:
        return None
    used = (Decimal, decimal.Decimal, decimal.Context, decimal.localcontext)
    made = (_decimal.Decimal, _decimal.Decimal, _decimal.Context,
            _decimal.localcontext)
    if any(one is not other for one, other in zip(used, made)):
        return None
    return _decimal.__libmpdec_version__


def init_context(digits=DIGITS):
    """A context in which every operation is exact or raises."""
    return decimal.Context(
        prec=digits, rounding=decimal.ROUND_DOWN, Emin=decimal.MIN_EMIN,
        Emax=decimal.MAX_EMAX, capitals=1, clamp=0,
        traps=[decimal.Inexact, decimal.Rounded, decimal.InvalidOperation,
               decimal.DivisionByZero, decimal.Overflow, decimal.Underflow,
               decimal.Subnormal, decimal.Clamped, decimal.FloatOperation])


def exact(digits=None):
    """`with exact():` runs its block in the exact context."""
    return decimal.localcontext(
        init_context(DIGITS if digits is None else digits))


def not_whole(text):
    raise Malformed('not a whole number: %s' % text)


def no_key_twice(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise Malformed('the key %r appears twice' % key)
        out[key] = value
    return out


def read(infile):
    """The certificate, every number a decimal read from its digits."""
    with open(infile, encoding='utf-8') as f:
        return json.load(f, parse_int=Decimal, parse_float=not_whole,
                         parse_constant=not_whole,
                         object_pairs_hook=no_key_twice)


def whole(x, name, least):
    """x, when it is a whole number of at least `least`."""
    if (not isinstance(x, Decimal) or not x.is_finite()
            or x.as_tuple().exponent != 0 or x < least):
        raise Malformed('%s is not a whole number >= %s: %r'
                        % (name, least, x))
    return x


def text(n):
    """The digits of a whole number, as a certificate's keys write it."""
    return format(n, 'f')


def gcd(a, b):
    """Euclid's algorithm on non-negative whole numbers."""
    while b != ZERO:
        a, b = b, a % b
    return a


def small_prime(n):
    """Trial division; used below SMALL only."""
    if n < TWO:
        return False
    d = TWO
    while d * d <= n:
        if n % d == ZERO:
            return False
        d += ONE
    return True


def phi(r, q):
    """1 + q + ... + q^(r-1), as (q^r - 1)/(q - 1), for q >= 2."""
    top = q ** r - ONE
    if top % (q - ONE) != ZERO:
        raise ArithmeticError('q - 1 does not divide q^r - 1')
    return top // (q - ONE)


def root_floor(m, k):
    """The largest x with x^k <= m, for m >= 1 and k >= 2, by bisection."""
    lo, hi = ONE, TEN ** (Decimal(m.adjusted() + 1) // k + ONE)
    while lo < hi:
        mid = (lo + hi + ONE) // TWO
        if mid ** k <= m:
            lo = mid
        else:
            hi = mid - ONE
    return lo


def is_perfect_power(m):
    """Whether m = x^k for some k >= 2. A prime k is enough: x^(ab) is
    the b-th power of x^a."""
    k = TWO
    while TWO ** k <= m:
        if small_prime(k) and root_floor(m, k) ** k == m:
            return True
        k += ONE
    return False


def check_prime(n, proofs, depth=0):
    """Condition P: n is prime, by trial division below SMALL, else by
    Pocklington's theorem (the page's section 4.1) from proofs[n] =
    {'n', 'F': [[p, e], ...], 'a': {p: witness}, 'sub': {p: proof}}."""
    whole(n, 'a prime', TWO)
    if depth > DEEPEST:
        raise Malformed('primality proofs nested too deep')
    if n < SMALL:
        if not small_prime(n):
            raise Refused('P: %s is not prime' % n)
        return
    proof = proofs.get(text(n)) if isinstance(proofs, dict) else None
    if not isinstance(proof, dict) or proof.get('n') != n:
        raise Refused('P: no proof for %s' % n)
    witnesses = proof.get('a') or {}
    part = ONE
    for item in proof.get('F') or []:
        if not isinstance(item, list) or len(item) != 2:
            raise Malformed('a factor of F is not a pair: %r' % (item,))
        p, e = whole(item[0], 'p', TWO), whole(item[1], 'e', ONE)
        check_prime(p, proof.get('sub') or {}, depth + 1)
        if (n - ONE) % p != ZERO:
            raise Refused('P: %s does not divide %s - 1' % (p, n))
        a = whole(witnesses.get(text(p)), 'a witness', TWO)
        if a >= n or pow(a, n - ONE, n) != ONE:
            raise Refused('P: witness %s fails Fermat for %s' % (a, n))
        if gcd(n, (pow(a, (n - ONE) // p, n) + n - ONE) % n) != ONE:
            raise Refused('P: witness %s fails for p = %s of %s' % (a, p, n))
        part *= p ** e
    if (n - ONE) % part != ZERO or part * part < n:
        raise Refused('P: the factored part of %s - 1 is too small' % n)


def check_two_primes(m, witness):
    """Condition W: m has at least two different prime factors."""
    a = whole(witness, 'a Fermat witness', TWO)
    if a >= m:
        raise Malformed('witness %s is not below %s' % (a, m))
    if pow(a, m - ONE, m) == ONE:
        raise Refused('W: %s does not show %s composite' % (a, m))
    if is_perfect_power(m):
        raise Refused('W: %s is a perfect power' % m)


def shown_to_divide(r, q, why, special, parents, phi_of):
    """Condition S2: the reason `why` shows that q divides N."""
    if why == 'r':
        return q == r
    if why == 'half':
        return special is not None and ((special + ONE) // TWO) % q == ZERO
    if isinstance(why, dict):
        earlier = whole(why.get('phi_of'), 'phi_of', TWO)
        return earlier in parents and phi_of(earlier) % q == ZERO
    return False


def check_steps(r, case, proofs, phi_of):
    """Conditions P, S2 and S3; the parents of the case, in order."""
    special = case.get('special')
    parents = []
    for step in case.get('steps') or []:
        if not isinstance(step, dict):
            raise Malformed('a step is not a map')
        q, why = whole(step.get('parent'), 'a parent', TWO), step.get('from')
        check_prime(q, proofs)
        if special is not None and q == special:
            raise Refused('S3: the special prime %s is used as a parent' % q)
        if not shown_to_divide(r, q, why, special, parents, phi_of):
            raise Refused('S2: %s is not shown to divide N (%r)' % (q, why))
        if q in parents:
            raise Malformed('parent %s appears twice' % q)
        parents.append(q)
    return parents


def is_counted(r, m, of, parents, phi_of):
    """Condition C1 for the counted number m."""
    if of == 'parent':
        return m in parents and m % r == ONE
    of = whole(of, 'of', TWO)
    return of in parents and phi_of(of) % m == ZERO and m % r != ZERO


def check_counted(r, case, parents, phi_of):
    """Conditions C1, W, C3 and C4; the count the case reaches."""
    special = case.get('special')
    total, seen = ZERO, []
    for item in case.get('counted') or []:
        if not isinstance(item, dict):
            raise Malformed('a counted number is not a map')
        m = whole(item.get('m'), 'a counted number', TWO)
        if not is_counted(r, m, item.get('of'), parents, phi_of):
            raise Refused('C1: %s is not a counted number (of %r)'
                          % (m, item.get('of')))
        count = item.get('count', ONE)
        if count == TWO and isinstance(count, Decimal):
            check_two_primes(m, item.get('witness'))
        elif count != ONE or not isinstance(count, Decimal):
            raise Malformed('count of %s is %r' % (m, count))
        for other in seen:
            if gcd(m, other) != ONE:
                raise Refused('C3: %s and %s share a factor' % (m, other))
        seen.append(m)
        total += count
    coprime = special is not None and all(gcd(special, m) == ONE
                                          for m in seen)
    need = r if coprime else r + ONE
    if total < need:
        raise Refused('C4: case special = %s counts %s, needs %s'
                      % (special, total, need))
    return total


def check_cases(r, cert):
    """Conditions P to E over the cases; one report line a case."""
    proofs = cert.get('primes') or {}
    cache = {}

    def phi_of(q):
        if q not in cache:
            cache[q] = phi(r, q)
        return cache[q]

    report, specials, owed, mains = [], [], [], 0
    for case in cert['cases']:
        if not isinstance(case, dict):
            raise Malformed('a case is not a map')
        special = case.get('special')
        if special is None:
            mains += 1
        else:
            whole(special, 'a special prime', Decimal(3))
            if special % TWO == ZERO or special in specials:
                raise Malformed('special prime %s is even or repeated'
                                % special)
            specials.append(special)
        parents = check_steps(r, case, proofs, phi_of)
        total = check_counted(r, case, parents, phi_of)
        report.append('case special = %s: %d parents, count %s'
                      % (special, len(parents), total))
        if special is None:
            owed = [q for q in parents if q % FOUR == ONE and q != r]
    if mains != 1:
        raise Refused('E: exactly one main case is needed')
    missing = [text(q) for q in owed if q not in specials]
    if missing:
        raise Refused('E: no case for special prime in %r' % missing)
    return report


def check_certificate(cert):
    """Theorem S's conditions on a whole certificate; a report."""
    if not isinstance(cert, dict) or not isinstance(cert.get('cases'), list):
        raise Malformed('a certificate is a map with a list of cases')
    with exact():
        r = whole(cert.get('r'), 'r', Decimal(3))
        if r >= SMALL:
            raise Malformed('r = %s is too large for this checker' % r)
        if r % TWO == ZERO or not small_prime(r):
            raise Refused('R: r = %s is not an odd prime' % r)
        report = []
        if r % FOUR == ONE:
            if cert.get('cited_r_not_special') is not True:
                raise Refused('R: r = 1 mod 4 needs the cited fact on r')
            report.append('rests on a citation: the special prime is not r')
        return report + check_cases(r, cert)


def run(infile):
    """(exit code, lines to print) for one certificate file."""
    version = library()
    if version is None:
        return 3, ['NOT RUN this decimal module is not libmpdec']
    try:
        cert = read(infile)
        report = check_certificate(cert)
    except Refused as err:
        return 1, ['REFUSED %s' % err]
    except decimal.DecimalException as err:
        return 2, ['MALFORMED a number too large for exact arithmetic in '
                   '%d digits (%s)' % (DIGITS, type(err).__name__)]
    except (Malformed, ValueError, TypeError, KeyError, IndexError) as err:
        return 2, ['MALFORMED %s' % err]
    r = cert['r']
    return 0, report + [
        'integers: libmpdec %s, exact in %d digits' % (version, DIGITS),
        'HOLDS r = %s: no odd perfect number has every non-special prime '
        'to the power %s' % (r, r - 1)]


def main(argv=None):
    ap = argparse.ArgumentParser(
        description='Check an equal-exponent certificate on libmpdec '
        'decimals (the second checker).')
    ap.add_argument('-c', '--cert', required=True,
                    help='the certificate, a JSON file')
    args = ap.parse_args(argv)
    code, lines = run(args.cert)
    print('\n'.join(lines))
    return code


if __name__ == '__main__':
    sys.exit(main())
