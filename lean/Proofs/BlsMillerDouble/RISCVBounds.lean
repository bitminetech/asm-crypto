import Proofs.BlsMillerDouble.RISCVGeometry
import Proofs.BlsMiller.Grants

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.BlsMiller (Aligned Space Extents Schedule Stage)

theorem space {s : Crypto.RISCV64.CPU} (e : Extents (locations s) 816) :
    Space (locations s) 816 := ⟨geometry s,e⟩

theorem alignment {s : Crypto.RISCV64.CPU} (stack : (s.reg 2).toNat % 16 = 0)
    (point : (locations s).t.toNat % 8 = 0)
    (scalar : (locations s).p.toNat % 8 = 0)
    (line : (locations s).line.toNat % 8 = 0) : Aligned (locations s) := by
  have work : (locations s).work.toNat % 16 = 0 := by
    change (s.reg 2 - 816#64).toNat % 16 = 0
    rw [BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,stack]
    decide
  refine ⟨?_,scalar,work⟩
  intro b
  cases b with
  | state => exact point
  | affine => exact scalar
  | line => exact line
  | work =>
    change (locations s).work.toNat % 8 = 0
    omega

theorem first_checked :
    schedule.checked.valid firstSites 32 240 = true := by
  have read : first.all Stage.sources = true := by decide +kernel
  exact Schedule.checked_valid first_sites (by rw [first_plan_exact]; exact read)

theorem remaining_checked :
    schedule.checked.valid remainingSites 268 484 = true := by
  have read : remaining.all Stage.sources = true := by decide +kernel
  exact Schedule.checked_valid remaining_sites (by rw [remaining_plan_exact]; exact read)

#print axioms space
#print axioms alignment
#print axioms first_checked
#print axioms remaining_checked

end Crypto.BlsMillerDouble.RISCV64
