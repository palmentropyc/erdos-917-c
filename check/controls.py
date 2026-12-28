"""Altered certificates and targets that both verifiers must refuse, each for the stated reason."""
import copy, json, os, subprocess, sys, tempfile
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); bad = 0


def expect(name, reason, C, *extra):
    global bad
    for prog in ('verify_plain.py', 'verify_arrays.py'):
        with tempfile.TemporaryDirectory() as tmp:
            f = os.path.join(tmp, 'c.json'); json.dump(C, open(f, 'w'))
            p = subprocess.run([sys.executable, os.path.join(HERE, prog), f, *extra], capture_output=True, text=True, timeout=3600)
        last = (p.stdout.strip().splitlines() or ['no output'])[-1]; ok = p.returncode != 0 and last.startswith('FAILED') and reason in last; bad += not ok
        print(('refused as expected  ' if ok else 'ACCEPTED OR CRASHED  ') + name + ' [' + prog + ']: ' + last, flush=True)


C = json.load(open(os.path.join(HERE, sys.argv[1] if len(sys.argv) > 1 else 'cert_chain.json')))
expect('target lowered by 1/10000', '(F1) is violated', C, '--target', str(Fraction(C['target']) - Fraction(1, 10000)))
expect('only the graphs with K5 left out in (F1), so that the join of K2 and C5 is kept', '(F1) is violated', C, '--only-k5')
for key, text, reason in (('d', 'Theorem F removed', '(F2)'), ('c', 'degree bound for P removed', '(F2)'), ('e', 'Theorem D removed', '(F2)'), ('g2', 'Theorem R at matched pairs removed', '(F'),
                          ('r2', 'Corollary R1 removed', '(F3)'), ('G', 'chain terms removed', '(F1)'), ('a', 'terms (a) removed', '(F2)'), ('b', 'terms (b) removed', '(F2)'), ('f', 'terms (f) removed', '(F2)'),
                          ('h2', 'terms (i) removed', '(F'), ('mu', 'mu replaced by 0', '(F'), ('kK', 'kappa replaced by 0', '(F')):
    c = copy.deepcopy(C); c[key] = []
    if key in ('g2', 'r2', 'h2'): c[key[0] + '3'] = []
    if key == 'kK': c['kJ'] = []
    expect(text, reason, c)
c = copy.deepcopy(C); c['d'][0][-1] = -c['d'][0][-1]; expect('negative weight', 'negative', c)
c = copy.deepcopy(C); c['a'].append(c['a'][0]); expect('repeated key', 'repeated', c)
c = copy.deepcopy(C); t = max(range(len(c['lsq'])), key=lambda i: sum(v * v for r in c['lsq'][i][1] for v in r)); c['lsq'][t][1] = [[-v if i % 3 else v for i, v in enumerate(r)] for r in c['lsq'][t][1]]
expect('signs changed in a labelled square', '(F2)', c)
c = copy.deepcopy(C); c['types'][0], c['types'][1] = c['types'][1], c['types'][0]; expect('two types exchanged', '(F', c)
print('CONTROLS AS EXPECTED' if not bad else 'CONTROLS FAILED'); sys.exit(1 if bad else 0)
