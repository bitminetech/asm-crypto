import Proofs.BlsMillerDouble.ARMCode
import Proofs.BlsMillerDouble.CopyZ
import Proofs.BlsG2Add.ARMFillOne

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsG2Add.ARM64 (CopyArguments CopyReady copy_effect)
open Arm64 (State)

def copyArgs := [addImm .x11 .x22 672, addImm .x12 .x20 192]

theorem copy_setup {l : Layout} {s : State} (p : Pointers l s) :
    CopyArguments s (runDecoded copyArgs s) (l.work + 672#64) (l.t + 192#64) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyArgs, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg,
      State.writeReg64, State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, BitVec.add_assoc, addWithCarry64_add]
  · exact p.work
  · exact p.point

theorem copy_effect_z {l : Layout} {s : State} (v : l.Valid) (dbl : l.addition = false)
    (p : Pointers l s)
    (reads : ∀ i : Fin 12, s.mem.canRead (l.work + 672#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writes : ∀ i : Fin 12, s.mem.canWrite (l.t + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded copyZ s
    Finish l false s.mem t.mem ∧ t.pc = s.pc + 56#64 ∧ t.sp = s.sp ∧ t.status = s.status := by
  obtain ⟨src, dst, sep⟩ := copy_regions v dbl
  have ready : CopyReady s (l.work + 672#64) (l.t + 192#64) 6 := ⟨src, dst, sep, reads, writes⟩
  have h := copy_effect (copy_setup p) ready
  dsimp only
  rw [copyZ, run_append]
  exact ⟨copy_finish v h.memory, h.pc, h.stack, h.live⟩

#print axioms copy_setup
#print axioms copy_effect_z

end Crypto.BlsMillerDouble.ARM64
