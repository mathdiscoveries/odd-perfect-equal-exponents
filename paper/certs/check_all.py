#!/usr/bin/env python3
"""Replay both certificate checkers on the 18 cases r = 79..167.

Each certificate in this folder (rNNN.json) is a factor-chain certificate
in the format of Definition 9 of the paper (Section 3). Two checkers read
every certificate:

- checkers/t2_cert.py: Python integers, standard library only; Phi(q) by
  Horner's rule, gcd by math.gcd;
- checkers/t2_cert2.py: libmpdec decimals at 200000 digits in a context
  that traps every rounding; Phi(q) as (q^r - 1)/(q - 1) with the
  division checked exact, gcd by a written-out Euclid loop.

They are not independent in authorship: the same author wrote both, in
Python, and had read the first before writing the second. They apply the
same written conditions (Theorem 10) and run on the same interpreter and
the same json parser. What differs is the arithmetic library and several
algorithms, listed above. `checkers/t2_cert.py` is byte-identical to the
finding bundle's archived copy (`ab79be01d6eab149fc521afcc18f93e223b60a0e43a6d71f0aa654d8e9bb5adc`).
`checkers/t2_cert2.py` is a reader copy with neutralized module docstring
(its executable code matches the archived finding source
`4c9647e0fb7e02a52e3a74b1a286f7368ed82f5b70fab0a50cdee911a14bf63e` AST-for-AST,
verified by `recompute.py`). This driver refuses to run if either
copy's SHA-256 differs from the pinned value below. A checker exits 0
only when every condition R, P, S2, S3, C1, W, C3, C4, E holds. For
r = 1 (mod 4) both also require the certificate flag for the fact that
r is not the special prime; Theorem 1 of the paper (a Lean theorem)
supplies that fact. The driver prints, per certificate, its SHA-256 and
each checker's last line, and exits 0 only when all 36 runs exit 0 and
print HOLDS.

Each checker runs as `python -I -X int_max_str_digits=0` (certificates
hold integers of more than 4300 digits); the 36 runs go in parallel.
Run from the repository root:
    python3 -I papers/odd-perfect-equal-exponents/draft2/certs/check_all.py
"""
# Standard Library
import hashlib
import os
import pathlib
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
CHECKERS = HERE / 'checkers'
PINNED = {
    't2_cert.py':
        'ab79be01d6eab149fc521afcc18f93e223b60a0e43a6d71f0aa654d8e9bb5adc',
    't2_cert2.py':
        '16e8b6fa04fab6a932e81729b4698d4ca70290bbf4715d6127984fcf93df7c5e',
}
PRIMES = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
          151, 157, 163, 167]


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_checker(name, cert):
    proc = subprocess.run(
        [sys.executable, '-I', '-X', 'int_max_str_digits=0',
         str(CHECKERS / name), '-c', str(cert)],
        capture_output=True, text=True)
    lines = proc.stdout.strip().splitlines()
    last = lines[-1] if lines else ''
    # Progress goes to stderr so stdout (the hashed record) stays fixed.
    print('done %s %s exit %d' % (cert.name, name, proc.returncode),
          file=sys.stderr, flush=True)
    return proc.returncode, last


def main():
    for name in ('t2_cert.py', 't2_cert2.py'):
        digest = sha256(CHECKERS / name)
        if digest != PINNED[name]:
            print('checker %s sha256 %s differs from the pinned %s'
                  % (name, digest, PINNED[name]))
            return 2
        print('checker %s sha256 %s' % (name, digest))
    jobs = [(r, name) for r in PRIMES for name in ('t2_cert.py', 't2_cert2.py')]
    with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as pool:
        results = list(pool.map(
            lambda job: run_checker(job[1], HERE / ('r%d.json' % job[0])),
            jobs))
    done = dict(zip(jobs, results))
    ok = 0
    for r in PRIMES:
        cert = HERE / ('r%d.json' % r)
        print('r = %d  cert sha256 %s' % (r, sha256(cert)))
        for name in ('t2_cert.py', 't2_cert2.py'):
            code, last = done[(r, name)]
            good = code == 0 and last.startswith('HOLDS r = %d:' % r)
            ok += good
            print('  %s exit %d: %s' % (name, code, last))
    total = 2 * len(PRIMES)
    print('%d of %d checker runs hold' % (ok, total))
    if ok != total:
        return 1
    print('ALL HOLD: r = 79..167, %d certificates, 2 checkers each'
          % len(PRIMES))
    return 0


if __name__ == '__main__':
    sys.exit(main())
