import Proofs.BlsMillerDouble.X86Geometry
import Proofs.BlsMiller.Grants

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller (Aligned Space Extents Schedule Stage)

theorem space {s : X86.Cpu} (e : Extents (locations s) 824) :
    Space (locations s) 824 := ⟨geometry s,e⟩

theorem alignment {s : X86.Cpu} (stack : (s.regs.get .rsp).toNat % 16 = 8)
    (point : (locations s).t.toNat % 8 = 0)
    (scalar : (locations s).p.toNat % 8 = 0)
    (line : (locations s).line.toNat % 8 = 0) : Aligned (locations s) := by
  have work : (locations s).work.toNat % 16 = 0 := by
    change (s.regs.get .rsp - 824#64).toNat % 16 = 0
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

theorem first_checked (adx : Bool) :
    (schedule adx).checked.valid firstSites 29 343 = true := by
  have read : first.all Stage.sources = true := by decide +kernel
  exact Schedule.checked_valid (first_sites adx) (by rw [first_plan_exact]; exact read)

theorem remaining_checked (adx : Bool) :
    (schedule adx).checked.valid remainingSites 445 781 = true := by
  have read : remaining.all Stage.sources = true := by decide +kernel
  exact Schedule.checked_valid (remaining_sites adx) (by rw [remaining_plan_exact]; exact read)

#print axioms space
#print axioms alignment
#print axioms first_checked
#print axioms remaining_checked

end Crypto.BlsMillerDouble.X86_64
