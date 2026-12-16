import Proofs.BlsG2Mul.RISCVStandardCopyOutside
import Proofs.BlsG2Mul.RISCVStandardInitInfinity

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
attribute [local irreducible] Crypto.BlsG2MulProfileImage.riscvInstructions execute
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem initialized_infinity_frame (s : CPU)
    (dv : (⟨s.reg 2#5, 288⟩ : Crypto.Baseline.Region).Valid)
    (sv : (⟨s.reg 21#5, 288⟩ : Crypto.Baseline.Region).Valid)
    (apart : (⟨s.reg 2#5, 288⟩ : Crypto.Baseline.Region).Disjoint ⟨s.reg 21#5, 288⟩)
    (p : BitVec 64) (outside : ¬(⟨s.reg 2#5, 288⟩ : Crypto.Baseline.Region).Contains p) :
    (initializedInfinity s).mem.cells p = s.mem.cells p := by
  let mid := execute initArgs s
  have eff := init_args_effect s
  have da : mid.reg 30#5 = s.reg 2#5 := eff.2.1
  have sa : mid.reg 29#5 = s.reg 21#5 := eff.1
  have ma : mid.mem = s.mem := eff.2.2.2.1
  have vd : (copyDest mid).Valid := by simpa only [copyDest, da] using dv
  have vs : (copySource mid).Valid := by simpa only [copySource, sa] using sv
  have sep : (copyDest mid).Disjoint (copySource mid) := by simpa only [copyDest, copySource, da, sa] using apart
  have away : ¬(copyDest mid).Contains p := by simpa only [copyDest, da] using outside
  have frame := copy_prefix_outside mid eff.2.2.1 vd vs sep p away
  change (copyPrefix mid 36).mem.cells p = s.mem.cells p
  rw [frame, ma]

#print axioms initialized_infinity_frame
end Crypto.BlsG2Mul.Standard.RISCV64
