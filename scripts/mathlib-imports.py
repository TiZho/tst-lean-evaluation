"""Liste les imports mathlib du projet et des modules stochastiques utilisés."""
import re
from pathlib import Path

pending = [Path("TST.lean"), Path("TSTIto.lean"), Path("TSTFinite.lean"), Path("TSTGaussian.lean"),
           Path("TSTStationary.lean"), Path("TSTVectorBrownian.lean"), Path("TSTConvergence.lean"),
           Path("TSTPotentialBalance.lean"), Path("TSTPredictable.lean"), Path("TSTLocalIto.lean"),
           Path("TSTV10.lean")]
seen = set()
imports = set()
while pending:
    source = pending.pop()
    if source in seen:
        continue
    seen.add(source)
    for name in re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)", source.read_text(), re.M):
        package = name.split(".")[0]
        if package == "Mathlib":
            imports.add(name)
        elif package in {"TST", "BrownianMotion", "MathFin"}:
            root = Path(".") if package == "TST" else Path(".lake/packages") / package
            pending.append(root / (name.replace(".", "/") + ".lean"))
print("\n".join(sorted(imports)))
