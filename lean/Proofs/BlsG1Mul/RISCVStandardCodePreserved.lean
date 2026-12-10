import Proofs.BlsG1Mul.RISCVStandardDoubleCodePreserved
import Proofs.BlsG1Mul.RISCVStandardAddCodePreserved

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem code_state_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (code : CodeState entry s) : CodeState entry t :=
  ⟨run.keeps_code code.loaded, image_grants_preserved entry s t run code.grants,
    double_code_preserved entry s t run stack frame code,
    add_code_preserved entry s t run stack frame code⟩

#print axioms code_state_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
