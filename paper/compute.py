"""Hermetic exact computation for the manuscript.

Odd perfect numbers with equal non-special exponents r - 1. Integers and
fractions only. Reads only the inputs declared in `[compute] inputs`:

- certs/rNNN.json: the 18 certificates for 79 <= r <= 167 (Table 2);
- certs/check_all.out, certs/third_check.out: the checker transcripts;
- certs/checkers/t2_cert.py, t2_cert2.py: the two pinned checker sources;
- inputs/check_all-driver.txt, inputs/third_check-replay.txt: byte-identical
  text copies of certs/check_all.py and certs/third_check.py (their
  SHA-256 digests are checked against the trust-boundary pins; they are
  staged as text because the sandbox audits every `.py` input and both
  drivers launch subprocesses);
- inputs/lean-receipt-opn.json: an earlier receipt of the Opn target, for
  the sources before a change of comments in Opn/Sanity.lean;
- inputs/lean-toolchain.txt: byte copy of the package lean-toolchain;
- inputs/lean/comparator.json: byte copy of the Palomar comparator.json;
- trust-boundary.json and references-checked.md.

The manuscript prints emitted values through `\\val`, `\\valword`,
`\\valratio` or `\\valtable`, and the abstract through placeholders in
paper.toml. Not every emitted value is printed. The counts in the generated
verification summary come from neither.
"""

# Standard Library
import ast
import contextlib
from fractions import Fraction
import hashlib
import io
import json
from math import gcd
from pathlib import Path
import re
import sys

# First Party
from ouropen_emit import Emitter

sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
CERTS = HERE / 'certs'
STANDARD_AXIOMS = 'propext, Classical.choice, Quot.sound'

# Section 1 Python box, character for character as printed in the paper.
BOX_SRC = '''\
def phi(q):
    return q*q + q + 1
assert phi(3) == 13 and phi(13) == 3 * 61
assert phi(61) == 3 * 13 * 97 and phi(97) == 3 * 3169
forced = {13, 61, 97, 3169}
assert all(q % 3 == 1 for q in forced)
print(len(forced) - 1, '>', 3 - 1)
'''

# Prime r = 2 beta + 1 excluded in print (Table 1), from the literature.
PRINTED = (3, 5, 7, 11, 13, 17, 23, 29, 37)


def _python_box():
    def phi(q):
        return q*q + q + 1
    assert phi(3) == 13 and phi(13) == 3 * 61
    assert phi(61) == 3 * 13 * 97 and phi(97) == 3 * 3169
    forced = {13, 61, 97, 3169}
    assert all(q % 3 == 1 for q in forced)
    print(len(forced) - 1, '>', 3 - 1)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def phi(q, r):
    """The geometric sum 1 + q + ... + q^(r-1)."""
    return sum(q ** j for j in range(r))


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def equal_exponents(r, n):
    """Some prime pi has every other prime of n at exponent r - 1."""
    f = factor(n)
    return any(all(e == r - 1 for q, e in f.items() if q != pi)
               for pi in list(f) + [2])


def equal_exponent_example(r, k):
    """Product of the k least odd primes, all to the power r - 1 except
    the least prime that is 1 modulo 4, which appears once."""
    primes = []
    p = 3
    while len(primes) < k:
        if is_prime(p):
            primes.append(p)
        p += 2
    pi = next(q for q in primes if q % 4 == 1)
    out = 1
    for q in primes:
        out *= q if q == pi else q ** (r - 1)
    return out


def is_perfect_odd(n):
    f = factor(n)
    s = 1
    for q, e in f.items():
        s *= sum(q ** j for j in range(e + 1))
    return n % 2 == 1 and s == 2 * n


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def check_python_box(em):
    """Run the box and prove the run used exactly the printed code."""
    module = ast.parse(Path(__file__).read_text(encoding='utf-8'))
    fn = next(node for node in module.body
              if isinstance(node, ast.FunctionDef)
              and node.name == '_python_box')
    ran = [ast.dump(node) for node in fn.body]
    printed = [ast.dump(node) for node in ast.parse(BOX_SRC).body]
    em.check('python_box_ast_matches_printed', ran == printed)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        _python_box()
    out = buf.getvalue().strip()
    em.check('python_box_stdout', out == '3 > 2', out)
    n_lines = len(BOX_SRC.strip().splitlines())
    em.check('python_box_short', 5 <= n_lines <= 10, str(n_lines))
    em.emit('box_lines', n_lines, auxiliary=True,
            note='Lines of the Section 1 Python box')


def load_bounds(tb):
    """Theorem ranges from the trust-boundary claim texts."""
    claims = {c['id']: c for c in tb['claims']}
    lo_k, hi_k = map(int, re.search(
        r'(\d+) <= r <= (\d+)', claims['thm_kernel']['paper_claim']).groups())
    lo_x, hi_x = map(int, re.search(
        r'(\d+) <= r <= (\d+)',
        claims['thm_main167']['paper_claim']).groups())
    sub_hi = int(re.search(r'through (\d+)\.',
                           claims['thm_kernel']['assumptions']).group(1))
    return lo_k, hi_k, lo_x, hi_x, sub_hi


def load_certs():
    certs = {}
    for path in sorted(CERTS.glob('r*.json')):
        raw = path.read_bytes()
        data = json.loads(raw)
        certs[int(data['r'])] = (path, raw, data)
    return certs


def check_census(em, tb, certs):
    lo_k, hi_k, lo_x, hi_x, sub_hi = load_bounds(tb)
    odd = [r for r in range(lo_k, hi_x + 1) if r % 2 and is_prime(r)]
    kernel = [r for r in odd if r <= hi_k]
    submitted = [r for r in odd if r <= sub_hi]
    external = [r for r in odd if lo_x <= r <= hi_x]
    cert_rs = sorted(certs)
    em.check('census_partition', kernel + external == odd)
    em.check('cert_files_cover_tail',
             cert_rs == [r for r in odd if r > sub_hi])
    em.check('kernel_reconstructed_pair',
             [r for r in kernel if r > sub_hi] == cert_rs[:2])
    printed = [r for r in odd if r in PRINTED]
    rest = [r for r in odd if r not in PRINTED]
    em.check('printed_all_in_range', printed == list(PRINTED))
    low1 = [r for r in submitted if r % 4 == 1]
    low3 = [r for r in submitted if r % 4 == 3]
    high1 = [r for r in external if r % 4 == 1]
    em.check('reconstructed_pair_is_3_mod_4',
             all(r % 4 == 3 for r in cert_rs[:2]))
    nxt = hi_x + 1
    while not is_prime(nxt):
        nxt += 1
    # beta = 1 (mod 3) and beta = 2 (mod 5) mean 3 | r and 5 | r.
    for r in odd:
        b = (r - 1) // 2
        em.check('uniform_class_mod3_r%d' % r, (b % 3 == 1) == (r % 3 == 0))
        em.check('uniform_class_mod5_r%d' % r, (b % 5 == 2) == (r % 5 == 0))
    em.emit('n_odd_primes', len(odd), note='Odd primes r <= 167')
    em.emit('n_kernel', len(kernel), note='Odd primes r <= 83 (kernel)')
    em.emit('n_submitted', len(submitted),
            note='Odd primes r <= 73 (whole-certificate checker)')
    em.emit('n_external', len(external),
            note='Primes 89 <= r <= 167 (FastCert kernel checks)')
    em.emit('n_cert_files', len(cert_rs),
            note='Certificate files 79 <= r <= 167')
    em.emit('n_printed', len(printed), note='Classical printed exclusions')
    em.emit('n_remaining', len(rest), note='Primes not excluded in print')
    em.emit('n_low_mod3', len(low3), note='Primes r = 3 mod 4, r <= 73')
    em.emit('n_low_mod1', len(low1), note='Primes r = 1 mod 4, r <= 73')
    em.emit('low_mod1_list', ', '.join(map(str, low1)),
            tex=', '.join(map(str, low1)),
            note='The primes r = 1 mod 4 up to 73')
    em.emit('n_high_mod1', len(high1),
            note='Primes r = 1 mod 4 with 89 <= r <= 167')
    em.emit('high_mod1_list', ', '.join(map(str, high1)),
            tex=', '.join(map(str, high1)),
            note='The primes r = 1 mod 4 with 89 <= r <= 167')
    em.emit('next_prime', nxt, note='Next prime after 167')
    em.emit('next_beta', (nxt - 1) // 2, note='Half-exponent at next prime')
    em.emit('next_weight', nxt + 1, note='Main-case weight needed at 173')
    return odd, submitted, external, cert_rs, low1, high1


def check_r3_certificate(em):
    r = 3
    p3 = phi(3, r)
    p13 = phi(p3, r)
    q61 = p13 // r
    p61 = phi(q61, r)
    q97 = p61 // (r * p3)
    p97 = phi(q97, r)
    q3169 = p97 // r
    em.check('r3_main_chain',
             p13 == r * q61 and p61 == r * p3 * q97 and p97 == r * q3169)
    half13 = (p3 + 1) // 2
    q19 = phi(half13, r) // r
    q127 = phi(q19, r) // r
    half61 = (q61 + 1) // 2
    q331 = phi(half61, r) // r
    half97 = (q97 + 1) // 2
    em.check('r3_case_factors',
             phi(half13, r) == r * q19 and phi(q19, r) == r * q127
             and phi(half61, r) == r * q331 and half97 % half13 == 0)
    for p in (r, half13, p3, q19, half61, q61, q97, q127, q331, q3169):
        em.check('r3_prime_%d' % p, is_prime(p))
    cases = {
        'main': [p3, q61, q97, q3169],
        p3: [half13, q19, q127],
        q61: [half61, q331, p3],
        q97: [half13, p3, q61],
    }
    for name, counted in cases.items():
        need = r + 1 if name == 'main' else r
        em.check('r3_case_%s_count' % name, len(counted) >= need)
        em.check('r3_case_%s_residues' % name,
                 all(m % r == 1 for m in counted))
        if name != 'main':
            em.check('r3_case_%s_coprime' % name,
                     all(gcd(m, name) == 1 for m in counted))
    # In the case pi = 13 the half-successor 7 is 1 mod 3 as a parent.
    em.check('r3_half13_residue', half13 % r == 1)
    em.emit('r3_q13', p3, note='Phi_3(3) = 13')
    em.emit('r3_q61', q61, note='Phi_3(13) = 3 * 61')
    em.emit('r3_q97', q97, note='Phi_3(61) = 3 * 13 * 97')
    em.emit('r3_q3169', q3169, auxiliary=True,
            note='Phi_3(97) = 3 * 3169; printed only in the verbatim box')
    em.emit('r3_q19', q19, note='Phi_3(7) = 3 * 19')
    em.emit('r3_q127', q127, note='Phi_3(19) = 3 * 127')
    em.emit('r3_half61', half61, note='(61 + 1)/2')
    em.emit('r3_q331', q331, note='Phi_3(31) = 3 * 331')


def check_lemma7(em):
    """Constants in the proof of Lemma 7 (r divides N)."""
    q1 = 3  # least odd prime
    r_min = 3
    x = Fraction(1, q1 * q1)
    product = Fraction(1)
    for k in range(12):
        em.check('lemma7_doubling_%d' % k,
                 (1 - x) * product == 1 - x ** (2 ** k))
        em.check('lemma7_doubling_bound_%d' % k,
                 product < 1 / (1 - x))
        product *= 1 + x ** (2 ** k)
    # Least prime that is 1 modulo 4 and modulo the least odd prime r.
    pi_min = next(p for p in range(r_min + 1, 4 * r_min * r_min)
                  if is_prime(p) and p % 4 == 1 and p % r_min == 1)
    em.check('lemma7_pi_min_is_4r_plus_1', pi_min == 4 * r_min + 1)
    factors = (Fraction(pi_min, pi_min - 1), Fraction(q1, q1 - 1),
               1 / (1 - x))
    cap = factors[0] * factors[1] * factors[2]
    em.check('lemma7_cap_below_two', cap < 2)
    em.emit('lem_x', x, note='x = 1/9 in the proof of Lemma 7')
    em.emit('lem_doubling', 1 / (1 - x), note='Doubling-product bound 9/8')
    em.emit('lem_pi_min', pi_min, note='pi >= 4r + 1 >= 13')
    em.emit('lem_cap_terms', cap,
            tex='\\cdot'.join('\\frac{%d}{%d}' % (f.numerator,
                                                   f.denominator)
                              for f in factors),
            note='13/12 * 3/2 * 9/8')
    em.emit('lem_cap_num', cap.numerator, note='Numerator of 117/64')
    em.emit('lem_cap_den', cap.denominator, note='Denominator of 117/64')


def check_examples(em):
    q, r = 11, 5
    v = phi(q, r)
    cof = v // r
    em.check('kanold_example',
             v == r * cof and v % (r * r) == r and cof % r == 1)
    em.emit('kanold_phi', v, tex=str(v), note='Phi_5(11)')
    em.emit('kanold_cof', cof, tex=str(cof), note='Phi_5(11) / 5')
    # Section 2 predicate examples: the least odd primes, every one to
    # the power r - 1 except the witness pi, the first prime 1 mod 4.
    small = equal_exponent_example(3, 3)
    big = equal_exponent_example(19, 2)
    em.check('ex_small_predicate', equal_exponents(3, small))
    em.check('ex_big_predicate', equal_exponents(19, big))
    em.check('ex_not_odd_perfect',
             not is_perfect_odd(small) and not is_perfect_odd(big))
    em.check('perfect_six', sum(d for d in range(1, 6) if 6 % d == 0) == 6)
    em.emit('ex_small', small, tex=str(small),
            note='3^2 * 5 * 7^2 satisfies EqualExponents 3')
    em.emit('ex_big', big, tex=str(big),
            note='3^18 * 5 satisfies EqualExponents 19')


def check_companion(em, cert_rs):
    """Proposition 12 witnesses at r = 3 and at the two kernel files."""
    witnesses = {}
    for r in [3] + cert_rs[:2]:
        cyc = phi(r, r)
        q = 2
        while not (cyc % q == 0 and is_prime(q)):
            q += 1
        em.check('companion_r%d_coprime' % r, gcd(r ** (r - 1), cyc) == 1)
        em.check('companion_r%d_mod_r2' % r, cyc % (r * r) == r + 1)
        em.check('companion_r%d_residue' % r,
                 (q - 1) % r == 0 and (q - 1) % (r * r) != 0)
        witnesses[r] = q
    em.check('companion_r3_is_13', witnesses[3] == phi(3, 3))
    em.emit('comp_q_a', witnesses[cert_rs[0]],
            note='Least prime factor of Phi_79(79), Proposition 12')
    em.emit('comp_q_b', witnesses[cert_rs[1]],
            note='Least prime factor of Phi_83(83), Proposition 12')


def check_certificates(em, tb, certs, cert_rs, external, high1):
    pins = {Path(a['path']).name: a['sha256']
            for art in tb['external_artifacts']
            for a in art['input_files']}
    third = (CERTS / 'third_check.out').read_text(encoding='utf-8')
    third_rows = {int(r): (int(c), h) for r, c, h in re.findall(
        r'^(\d+)\s+(\d+) cases\s+ACCEPT\s+([0-9a-f]{64})$', third, re.M)}
    em.check('third_check_inventory', sorted(third_rows) == cert_rs)
    em.check('third_check_rejections',
             re.search(r'^%d\s+omitted main case and invalid Fermat witness '
                       r'both rejected$' % cert_rs[-1], third, re.M)
             is not None)
    main_out = (CERTS / 'check_all.out').read_text(encoding='utf-8')
    rows = []
    branches = parents = entries = pairs = exact_named = 0
    large = set()
    flagged = []
    for r in cert_rs:
        path, raw, data = certs[r]
        digest = hashlib.sha256(raw).hexdigest()
        em.check('cert_r%d_pinned' % r, pins[path.name] == digest)
        em.check('cert_r%d_in_check_all' % r,
                 ('r = %d  cert sha256 %s' % (r, digest)) in main_out)
        for name in ('t2_cert.py', 't2_cert2.py'):
            em.check('cert_r%d_%s_holds' % (r, name), re.search(
                r'^  %s exit 0: HOLDS r = %d: no odd perfect number has '
                r'every non-special prime to the power %d$'
                % (re.escape(name), r, r - 1), main_out, re.M) is not None)
        cases = data['cases']
        em.check('cert_r%d_third' % r,
                 third_rows[r] == (len(cases), digest))
        mains = [c for c in cases if c['special'] is None]
        em.check('cert_r%d_one_main' % r, len(mains) == 1)
        main = mains[0]
        total = sum(x.get('count', 1) for x in main['counted'])
        for c in cases:
            counted = c['counted']
            weight = sum(x.get('count', 1) for x in counted)
            special = c['special']
            disjoint = special is not None and all(
                gcd(int(x['m']), int(special)) == 1 for x in counted)
            em.check('cert_r%d_weight' % r,
                     weight >= r + (0 if disjoint else 1))
            exact_named += int(disjoint and weight == r)
            branches += 1
            parents += len(c['steps'])
            entries += len(counted)
            pairs += len(counted) * (len(counted) - 1) // 2
        large.update(int(p) for p in data['primes'])
        digits = max(len(str(int(x['m']))) for c in cases
                     for x in c['counted'])
        if data.get('cited_r_not_special') is True:
            flagged.append(r)
        rows.append((r, (r - 1) // 2, len(cases), len(main['steps']), total,
                     r + 1, len(data['primes']), digits, digest[:12]))
    em.check('flagged_are_1_mod_4', flagged == high1)
    em.check('flagged_external_only', set(flagged) <= set(external))
    runs = re.search(r'^(\d+) of (\d+) checker runs hold$', main_out, re.M)
    em.check('check_all_runs',
             runs is not None and runs.group(1) == runs.group(2)
             and int(runs.group(2)) == 2 * len(cert_rs))
    em.check('check_all_final', re.search(
        r'^ALL HOLD: r = %d\.\.%d, %d certificates, 2 checkers each$'
        % (cert_rs[0], cert_rs[-1], len(cert_rs)), main_out, re.M)
        is not None)
    em.check('third_cases_total',
             sum(c for c, _ in third_rows.values()) == branches)
    table = '\n'.join(
        '$%d$ & $%d$ & $%d$ & $%d$ & $%d$ & $%d$ & $%d$ & $%d$ & '
        '\\texttt{%s} \\\\' % row for row in rows)
    em.emit_table('certs_table_rows', table)
    em.emit('n_branches', branches, note='Cases in the 18 certificates 79 <= r <= 167')
    em.emit('n_parent_steps', parents, note='Ordered parent steps')
    em.emit('n_entries', entries, note='Counted entries')
    em.emit('n_large_primes', len(large),
            note='Distinct Pocklington prime records')
    em.emit('n_checker_runs', int(runs.group(2)),
            note='Runs of the two checkers on the 18 files')
    em.emit('max_digits', max(x[7] for x in rows), auxiliary=True,
            note='Digits of the largest counted number (Table 2 column)')
    em.emit('n_coprime_pairs', pairs, auxiliary=True,
            note='Pairwise coprimality obligations')
    em.emit('n_exact_named', exact_named, auxiliary=True,
            note='Named cases meeting weight r exactly')


def check_checkers(em, tb):
    """Pins of the two checkers and parameters of all three replays."""
    arts = {a['id']: a for a in tb['external_artifacts']}
    driver_txt = HERE / 'inputs' / 'check_all-driver.txt'
    third_txt = HERE / 'inputs' / 'third_check-replay.txt'
    em.check('driver_copy_is_pinned_driver',
             sha256(driver_txt) == arts['cert-replay-79-167']['sha256'])
    em.check('third_copy_is_pinned_replay',
             sha256(third_txt) == arts['separate-replay']['sha256'])
    driver = driver_txt.read_text(encoding='utf-8')
    pinned = dict(re.findall(r"'(t2_cert2?\.py)':\s*'([0-9a-f]{64})'",
                             driver))
    main_out = (CERTS / 'check_all.out').read_text(encoding='utf-8')
    for name in ('t2_cert.py', 't2_cert2.py'):
        digest = sha256(CERTS / 'checkers' / name)
        em.check('driver_pin_%s' % name, pinned.get(name) == digest)
        em.check('transcript_pin_%s' % name,
                 ('checker %s sha256 %s' % (name, digest)) in main_out)
    em.check('driver_pins_two', len(pinned) == 2)
    src2 = (CERTS / 'checkers' / 't2_cert2.py').read_text(encoding='utf-8')
    digits = int(re.search(r'^DIGITS = (\d+)', src2, re.M).group(1))
    em.check('mpdec_context', 'decimal.ROUND_DOWN' in src2)
    third = third_txt.read_text(encoding='utf-8')
    rho = int(re.search(r'RHO_STEPS = (\d+)', third).group(1))
    em.check('third_uses_gmpy2', 'gmpy2.powmod' in third
             and 'gmpy2.is_power' in third)
    em.emit('mpdec_digits', digits,
            note='libmpdec precision of the second checker')
    em.emit('rho_iters', rho, note='Pollard rho iterations per attempt')
    em.emit('n_checkers', len(pinned) + 1, note='Certificate checkers')


def check_lean(em):
    """The Opn target receipt and the toolchain it pins."""
    rec = read_json(HERE / 'inputs' / 'lean-receipt-opn.json')
    chain = HERE / 'inputs' / 'lean-toolchain.txt'
    em.check('lean_opn_pass', rec['status'] == 'PASS')
    em.check('lean_opn_no_native', rec['allow_native_decide'] is False)
    em.check('lean_opn_kernel_bound', rec['kernel_bound'] is True)
    em.check('lean_opn_toolchain_pinned',
             sha256(chain) == rec['config_sha256']['lean-toolchain'])
    version = chain.read_text(encoding='utf-8').split(':')[1].strip()
    em.emit('lean_version', version, tex=version,
            note='Lean toolchain pinned by the Opn receipt')
    em.emit('lean_files', rec['source_files'],
            note='Source files of the Opn target')
    em.emit('lean_decls', rec['declarations_verified'],
            note='Public declarations in the Opn axiom inventory')
    comp = read_json(HERE / 'inputs' / 'lean' / 'comparator.json')
    names = comp['theorem_names']
    em.check('lean_compared_axioms', sorted(comp['permitted_axioms'])
             == sorted(STANDARD_AXIOMS.split(', ')))
    em.check('lean_compared_main', all(
        'OpnChallenge.' + n in names for n in (
            'notSpecial_of_prime',
            'no_odd_perfect_equal_exponents_all_primes_le_83',
            'no_odd_perfect_equal_exponents_89_to_167')))
    em.emit('n_compared', len(names),
            note='Theorems compared in the Palomar package')


def trust_wording_holds(tb):
    """The data behind the trust-flow captions printed in the paper.

    Check that no written claim names a full Lean declaration, and that
    any certificate-only claim points to pinned checker output. This
    ledger has no certificate-only claim, so no transcript is read here;
    check_certificates reads them. The check does not use the wording
    keys, which the reader copy omits.
    """
    arts = {a['id']: a for a in tb['external_artifacts']}
    for c in tb['claims']:
        if c['tier'] == 'written' and c['lean_decl']:
            return False
        if c['tier'] != 'cert_only':
            continue
        if not c['artifact_ids']:
            return False
        for aid in c['artifact_ids']:
            a = arts[aid]
            out = CERTS / Path(a['checker_stdout_path']).name
            if sha256(out) != a['checker_stdout_sha256']:
                return False
    return True


def check_trust(em, tb):
    claims = tb['claims']
    tiers = [c['tier'] for c in claims]
    em.check('trust_claim_count', len(claims) == 10)
    em.check('trust_kernel_claims',
             [c['tex_label'] for c in claims if c['tier'] == 'lean_kernel']
             == ['thm:kanold', 'thm:kernel', 'thm:main167', 'lem:rdivN',
                 'prop:companion', 'prop:factor-residue'])
    em.check('trust_cert_only',
             [c['tex_label'] for c in claims if c['tier'] == 'cert_only']
             == [])
    em.check('trust_main_three', sum(c['in_main'] for c in claims) == 3)
    em.check('trust_wording', trust_wording_holds(tb))
    main = [c for c in claims if c['in_main']]
    lean = [c for c in main if c['tier'] == 'lean_kernel']
    cond = [c for c in lean if c.get('nonvacuity_class')
            == 'conditional-on-open-problem']
    em.check('trust_abstract_is_main',
             [c['id'] for c in claims if c['in_abstract']]
             == [c['id'] for c in main])
    em.emit('main_claims', len(main), note='Main results')
    em.emit('main_lean', len(lean), note='Main results proved in Lean')
    em.emit('main_cond', len(cond),
            note='Main results conditional on an open problem')
    em.emit('main_witnessed', len(lean) - len(cond),
            note='Main results with witnessed hypotheses')
    em.emit('tb_kernel_claims', tiers.count('lean_kernel'), auxiliary=True,
            note='Kernel-proved claims in the trust boundary')
    em.emit('tb_claims', len(claims), auxiliary=True,
            note='Claims in the trust boundary')


def check_references(em):
    text = (HERE / 'references-checked.md').read_text(encoding='utf-8')
    rows = re.findall(r'^\| `([a-z0-9]+)` \|(.*)$', text, re.M)
    full = [k for k, rest in rows
            if rest.split('|')[2].strip().startswith('full text')]
    em.check('references_no_placeholder', '[to check]' not in text)
    em.check('references_one_paywalled',
             [k for k, _ in rows if k not in full] == ['mcdaniel1970'])
    em.emit_ratio('refs_read', len(full), len(rows),
                  note='Cited works read in full')


def main():
    em = Emitter()
    tb = read_json(HERE / 'trust-boundary.json')
    certs = load_certs()
    check_python_box(em)
    odd, submitted, external, cert_rs, low1, high1 = check_census(
        em, tb, certs)
    check_r3_certificate(em)
    check_lemma7(em)
    check_examples(em)
    check_companion(em, cert_rs)
    check_certificates(em, tb, certs, cert_rs, external, high1)
    check_checkers(em, tb)
    check_lean(em)
    check_trust(em, tb)
    check_references(em)
    em.emit('n_direct_kernel', len(submitted) - 1,
            note='Certificates r <= 73 checked whole by decide +kernel')
    em.save()


if __name__ == '__main__':
    main()
