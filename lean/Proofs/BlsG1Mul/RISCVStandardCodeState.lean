import Proofs.BlsG1Mul.RISCVStandardChildPlacement
import Proofs.BlsG1Mul.RISCVStandardResourcesPreserved
import Proofs.BlsG1Mul.RISCVStandardSharedFrame

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def doubleAnchor (entry s : CPU) : CPU := {s with pc := doubleBase entry.pc}
def addAnchor (entry s : CPU) : CPU := {s with pc := addBase entry.pc}

structure CodeState (entry s : CPU) : Prop where
  loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem
  grants : ImageGrants entry s
  double : DoubleCode (doubleAnchor entry s)
  add : AddCode (addAnchor entry s)

theorem double_anchor_at_call (entry s : CPU) (pc : s.pc = doubleBase entry.pc) :
    doubleAnchor entry s = s := by cases s; simp_all [doubleAnchor]

theorem add_anchor_at_call (entry s : CPU) (pc : s.pc = addBase entry.pc) :
    addAnchor entry s = s := by cases s; simp_all [addAnchor]

theorem CodeState.double_at_call (entry s : CPU) (code : CodeState entry s)
    (pc : s.pc = doubleBase entry.pc) : DoubleCode s := by
  simpa only [double_anchor_at_call entry s pc] using code.double

theorem CodeState.add_at_call (entry s : CPU) (code : CodeState entry s)
    (pc : s.pc = addBase entry.pc) : AddCode s := by
  simpa only [add_anchor_at_call entry s pc] using code.add

#print axioms CodeState.double_at_call
#print axioms CodeState.add_at_call
end Crypto.BlsG1Mul.Standard.RISCV64
