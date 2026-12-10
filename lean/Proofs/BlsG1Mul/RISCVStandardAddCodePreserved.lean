import Proofs.BlsG1Mul.RISCVStandardAddAnchorFacts
import Proofs.BlsG1Mul.RISCVStandardAddCodeGeneric

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem add_code_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (code : CodeState entry s) : AddCode (addAnchor entry t) := by
  let old := addAnchor entry s
  let new := addAnchor entry t
  have sameStack : activeStack new = activeStack old := by
    rw [show activeStack new = activeStack t from add_anchor_stack entry t,
      show activeStack old = activeStack s from add_anchor_stack entry s]
    unfold activeStack
    rw [stack]
  have valid := run.keeps_code code.loaded
  have grants := image_grants_preserved entry s t run code.grants
  have vn : Crypto.RISCV64.Linked.Loaded (imagesAt entry) new.mem := by
    rw [show new.mem = t.mem from add_anchor_mem entry t]
    exact valid
  have gn : ImageGrants entry new := by
    refine ⟨?_, grants.even⟩
    intro r
    rw [show new.mem = t.mem from add_anchor_mem entry t]
    exact grants.executable r
  have placed : Crypto.BlsG1Add.Standard.RISCV64.Placed new new :=
    add_placement entry new rfl vn gn
  exact add_code_preserved_generic entry s t old new run (add_anchor_mem entry s)
    (add_anchor_mem entry t) (add_anchor_stack entry s) sameStack rfl frame placed code.add

#print axioms add_code_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
