"""A controlled parameter port. Receives body text from an actual authorized read only."""
import json
import re
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from symbols import coefficient,GLYPHS,UNITS

PAT=re.compile("本法第(["+GLYPHS+"".join(UNITS)+"]+)条")

def parameter(text,coeffs):
    fields=set(PAT.findall(text))
    if len(fields)!=1: return None
    return coefficient(fields.pop(),coeffs)


if __name__=="__main__":
    coeffs=list(bytes.fromhex(input()))
    if len(coeffs)!=10 or any(c>9 for c in coeffs): raise ValueError("not decimal")
    for line in sys.stdin:
        print(json.dumps(parameter(json.loads(line),coeffs)),flush=True)
