import Proofs.BlsG2Mul.RISCVStandardCopyInfinity

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_prefix_outside (s : CPU) (count : s.reg 7#5 = 36#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) (p : BitVec 64)
    (outside : ¬(copyDest s).Contains p) :
    (copyPrefix s 36).mem.cells p = s.mem.cells p := by
  rw [copy_prefix_memory s count dv sv apart 36 (by decide)]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ dv _ outside)

theorem copied_infinity_frame (s : CPU)
    (dv : (⟨s.reg 2#5 + 288#64, 288⟩ : Crypto.Baseline.Region).Valid)
    (sv : (⟨s.reg 21#5, 288⟩ : Crypto.Baseline.Region).Valid)
    (apart : (⟨s.reg 2#5 + 288#64, 288⟩ : Crypto.Baseline.Region).Disjoint ⟨s.reg 21#5, 288⟩)
    (p : BitVec 64) (outside : ¬(⟨s.reg 2#5 + 288#64, 288⟩ : Crypto.Baseline.Region).Contains p) :
    (copiedInfinity s).mem.cells p = s.mem.cells p := by
  let mid := execute copyArgs s
  have eff := copy_args_effect s
  have da : mid.reg 30#5 = s.reg 2#5 + 288#64 := eff.2.1
  have sa : mid.reg 29#5 = s.reg 21#5 := eff.1
  have ma : mid.mem = s.mem := eff.2.2.2.1
  have vd : (copyDest mid).Valid := by simpa only [copyDest, da] using dv
  have vs : (copySource mid).Valid := by simpa only [copySource, sa] using sv
  have sep : (copyDest mid).Disjoint (copySource mid) := by simpa only [copyDest, copySource, da, sa] using apart
  have away : ¬(copyDest mid).Contains p := by simpa only [copyDest, da] using outside
  have frame := copy_prefix_outside mid eff.2.2.1 vd vs sep p away
  change (copyPrefix mid 36).mem.cells p = s.mem.cells p
  rw [frame, ma]

#print axioms copied_infinity_frame
end Crypto.BlsG2Mul.Standard.RISCV64
