import Proofs.BlsG1Mul.RISCVStandardFinalResources
import Proofs.BlsG1Mul.RISCVStandardAddAnchorFacts

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (pointRegion)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem output_preserved_generic (entry s t old new : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (oldMem : old.mem = s.mem) (newMem : new.mem = t.mem)
    (stack : activeStack new = activeStack old)
    (out : new.reg 9#5 = old.reg 9#5) (lit : new.reg 21#5 = old.reg 21#5)
    (pc : new.pc = old.pc)
    (res : FinalOutputResources old) : FinalOutputResources new := by
  have region (op) : Crypto.BlsG1Add.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op := by
    cases op <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.poolRegion, pc]
  have one : Crypto.BlsG1Add.Standard.RISCV64.oneRegion new =
      Crypto.BlsG1Add.Standard.RISCV64.oneRegion old := by
    simp only [Crypto.BlsG1Add.Standard.RISCV64.oneRegion, pc]
  have extent (r) : Crypto.BlsG1Add.Standard.RISCV64.extent new r =
      Crypto.BlsG1Add.Standard.RISCV64.extent old r := by
    cases r <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.extent,
      Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
  have literal : literalRegion new = literalRegion old := by unfold literalRegion; rw [lit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [out]; exact res.valid
  · rw [out]; exact res.aligned
  · intro i aligned fits
    rw [out, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact res.writable i aligned fits
  · rw [stack, out]; exact res.stackAway
  · rw [out, literal]; exact res.literalAway
  · intro op; rw [out, region]; exact res.poolAway op
  · rw [out, one]; exact res.oneAway
  · intro r; rw [out, extent]; exact res.codeAway r

theorem output_anchor_preserved (entry s t : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (stack : t.reg 2#5 = s.reg 2#5)
    (out : t.reg 9#5 = s.reg 9#5) (lit : t.reg 21#5 = s.reg 21#5)
    (res : FinalOutputResources (addAnchor entry s)) :
    FinalOutputResources (addAnchor entry t) := by
  apply output_preserved_generic entry s t (addAnchor entry s) (addAnchor entry t) run
  · exact add_anchor_mem entry s
  · exact add_anchor_mem entry t
  · rw [add_anchor_stack, add_anchor_stack]
    unfold activeStack
    rw [stack]
  · rw [add_anchor_reg, add_anchor_reg, out]
  · rw [add_anchor_reg, add_anchor_reg, lit]
  · rfl
  · exact res

#print axioms output_preserved_generic
#print axioms output_anchor_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
