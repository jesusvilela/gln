"""Reproduce the local dependency slice from the frozen source, without importing it."""
from pathlib import Path
import hashlib, re

src = (Path(__file__).resolve().parents[1] / 'Challenge.lean').read_bytes()
blob = hashlib.sha1(b'blob %d\0' % len(src) + src).hexdigest()
if blob != '5fce885445240d6c0f0cdb621c71ea8cbc56a400':
    raise SystemExit('Challenge.lean changed. Re-audit the line anchors before proceeding.')
lines = src.decode().splitlines()
# Disambiguate repeated names with a source position. Check references in each body.
nodes = {
    1154: ('trOn', []), 1181: ('dec', []), 1191: ('WeilDeligneRep₂', []),
    1204: ('Iso', [1191]), 1225: ('K', [1191]), 1228: ('prim', [1154, 1225]),
    1231: ('par', [1181, 1228]), 9917: ('finiteParameter', []),
    24630: ('ComplexWeilDeligne', [1191]),
    24636: ('IsWeilDeligneTensor', [24630]), 24773: ('IsComplexWeilDeligneOf', [24630]),
    34253: ('IsPair', [24773, 1231, 9917]),
    34264: ('ReciprocityDirectSums', [34253, 1231]),
    34273: ('Tensor', [34253, 24636, 1231]),
    34334: ('IsWeilDeligneSum', [24630]),
}
print('Challenge.lean', blob)
for pos, (name, deps) in nodes.items():
    if lines[pos-1].split()[1] != name:
        raise ValueError((pos, name, lines[pos-1]))
    end = lines.index('', pos)
    body = '\n'.join(lines[pos-1:end])
    for dep in deps:
        if not re.search(r'(?<!\w)' + nodes[dep][0] + r'(?!\w)', body):
            raise ValueError((pos, dep))
    print(f'{pos:5} {name:26} <-', ', '.join(nodes[d][0] for d in deps) or '(boundary)')

# Optional file-wide index. Edges are candidate references, never kernel dependencies.
# Overloaded short names are explicitly marked with all candidate source lines.
import sys
if '--index' in sys.argv:
    import csv
    from collections import defaultdict
    decl = re.compile(r'^(?:(?:private|protected|noncomputable|unsafe|partial) )*'
                      r'(def|theorem|lemma|abbrev|structure|class|axiom|inductive)\s+([^\s(:{]+)')
    positions = defaultdict(list)
    entries = []
    for line, s in enumerate(lines, 1):
        m = decl.match(s)
        if m:
            kind, name = m.groups()
            positions[name.split('.')[-1]].append(line)
            entries.append((line, kind, name))
    with open('challenge-index.tsv', 'w', newline='', encoding='utf-8') as out:
        writer = csv.writer(out, delimiter='\t')
        writer.writerow(['line', 'kind', 'name', 'mentions_sorry', 'candidate_references'])
        for line, kind, name in entries:
            end = next((p for p in range(line, len(lines)) if not lines[p].strip()
                        or decl.match(lines[p])), len(lines))
            body = '\n'.join(lines[line-1:end])
            tokens = set(re.findall(r"[\w']+", body))
            refs = []
            for token in sorted(tokens & positions.keys()):
                if len(token) < 3 or token == name.split('.')[-1]:
                    continue
                prev = [str(p) for p in positions[token] if p < line]
                if prev:
                    refs.append(token + '=' + ','.join(prev))
            writer.writerow([line, kind, name, 'sorry' in tokens, ' '.join(refs)])
    print(len(entries), 'declaration anchors written to challenge-index.tsv')
