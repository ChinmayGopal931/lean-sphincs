module

/- Adapted from leanEthereum/leanVM 0042b0f7, Quantum/Xmss/TableLaw.lean.
   Copyright (c) 2026 leanEthereum. MIT, see ../LICENSE-MIT. -/

public import Proof.Quantum.Sponge.Oracle.Hardwired.Runtime

@[expose] public section

/-!
# No hardwired cells

`hwEmpty X Z`: the hardwired-cell register with no cell of `h`, `k` or `k'` hardwired, the start of
runtime 2.
-/

namespace Quantum.Sponge

variable (X Z : Type) in
/-- No hardwired cells. -/
def hwEmpty : Hw X Z :=
  (Database.empty, Database.empty, Database.empty)

end Quantum.Sponge

end
