"""Replay a separately authored certificate checker with exact GMP operations."""
# Standard Library
import copy
import hashlib
import json
import os
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from importlib import import_module
from pathlib import Path

# Third Party
import gmpy2

SLUG = 'odd-perfect-equal-exponents'
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'findings' / SLUG / 'finding.json').is_file())
BASE = Path(__file__).resolve().parent
FINDING = ROOT / 'findings' / SLUG / 'evidence'
ARCHIVE = next(FINDING.glob('*/falsifier/check05_t2cert.py')).parent
PINS = {
    'check05_t2cert': 'ee6e40aeedb822b6f868ab811ada0cc34bcb8bb5e5956cd4e60217317b4fac7c',
    'check04_t2cert': '69cecb282ee62a752f3603839ecb6098012dd0c8363b7d012b013ff55a22d6bb',
    'opcheck': '1ee2307fb1519fcb91da4cca8ae7dd17357b7330bf1b8e38d54d5e82c8b1a4ee',
}
TRANSCRIPT = '5b3a3326478d0762d35b79a3facd5bdabb8ece2e4b2a95b38b2b5597e33d6d2a'
PRIMES = (157, 163, 167, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
          131, 137, 139, 149, 151)


def read_pinned(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f'digest mismatch for {path.name}')
    return raw


def certificate_hashes():
    transcript = read_pinned(BASE / 'check_all.out', TRANSCRIPT).decode()
    hashes = {int(r): h for r, h in re.findall(
        r'^r = (\d+)  cert sha256 ([0-9a-f]{64})$', transcript, re.M)}
    if hashes.keys() != set(PRIMES):
        raise ValueError('wrong certificate inventory')
    return hashes


def init_checker():
    for name, digest in PINS.items():
        read_pinned(ARCHIVE / f'{name}.py', digest)
    sys.dont_write_bytecode = True
    sys.set_int_max_str_digits(0)
    sys.path.insert(0, str(ARCHIVE))
    op = import_module('opcheck')
    c4 = import_module('check04_t2cert')
    c5 = import_module('check05_t2cert')
    # Every successful factor is subsequently certified by the archived code.
    # Its existing fallback handles a failed trial exactly as a large operand.
    op.RHO_STEPS = 1024
    op.certify = cache(op.certify)
    c4.phi = cache(c4.phi)
    c4.is_power = cache(gmpy2.is_power)
    c4.pow = cache(gmpy2.powmod)
    op.pow = gmpy2.powmod
    if hasattr(os, 'nice'):
        os.nice(5)
    return c4, c5


def plant(c4, c5, cert):
    altered = copy.deepcopy(cert)
    counted = altered['cases'][0]['counted']
    item = next(item for item in counted if item.get('count') == 2
                and item['m'] >= c4.FACTOR_LIMIT)
    item['witness'] = 1
    counted.remove(item)
    counted.insert(0, item)
    try:
        c5.check_cert(altered)
    except c4.Refused as error:
        if not str(error).startswith('W: no Fermat witness'):
            raise
    else:
        raise ValueError('accepted a false Fermat witness')
    altered = dict(cert, cases=[case for case in cert['cases']
                               if case['special'] is not None])
    try:
        c5.check_cert(altered)
    except c4.Refused as error:
        if not str(error).startswith('E: not exactly one main case'):
            raise
    else:
        raise ValueError('accepted a certificate without a main case')


def replay(job):
    r, digest = job
    c4, c5 = init_checker()
    cert = json.loads(read_pinned(BASE / f'r{r}.json', digest))
    if cert['r'] != r:
        raise ValueError(f'wrong certificate parameter at {r}')
    if r == 167:
        plant(c4, c5, cert)
    cases = c5.check_cert(cert)
    if len(cases) != len(cert['cases']):
        raise ValueError(f'missing cases at {r}')
    return r, len(cases), digest


def main():
    hashes = certificate_hashes()
    print(f'gmpy2 {gmpy2.version()}, {gmpy2.mp_version()}', flush=True)
    for name, digest in PINS.items():
        print(f'{name}.py {digest}', flush=True)
    jobs = [(r, hashes[r]) for r in PRIMES]
    with ProcessPoolExecutor(max_workers=3, max_tasks_per_child=1) as workers:
        for r, cases, digest in workers.map(replay, jobs):
            print(f'{r}  {cases} cases  ACCEPT  {digest}', flush=True)
            if r == 167:
                print('167  omitted main case and invalid Fermat witness both rejected', flush=True)
    print('All 18 independently authored checker replays accepted.')


if __name__ == '__main__':
    main()
