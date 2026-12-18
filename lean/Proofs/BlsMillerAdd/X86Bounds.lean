import Proofs.BlsMillerAdd.X86Geometry
import Proofs.BlsMiller.Grants

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Crypto.BlsMillerAdd.X86_64

open Crypto.BlsMiller (Aligned Space Extents Schedule Stage)

theorem space {s : X86.Cpu} (e : Extents (locations s) 728) :
    Space (locations s) 728 := ⟨geometry s,e⟩

theorem alignment {s : X86.Cpu} (stack : (s.regs.get .rsp).toNat % 16 = 8)
    (point : (locations s).t.toNat % 8 = 0)
    (affine : (locations s).q.toNat % 8 = 0) (scalar : (locations s).p.toNat % 8 = 0)
    (line : (locations s).line.toNat % 8 = 0) : Aligned (locations s) := by
  have work : (locations s).work.toNat % 16 = 0 := by
    change (s.regs.get .rsp - 728#64).toNat % 16 = 0
    rw [BitVec.toNat_sub,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),Nat.add_mod,stack]
    decide
  refine ⟨?_,scalar,work⟩
  intro b
  cases b with
  | state => exact point
  | affine => exact affine
  | line => exact line
  | work =>
    change (locations s).work.toNat % 8 = 0
    omega

theorem line_checked (adx : Bool) :
    (schedule adx).checked.valid lineSites 32 297 = true := by
  have read : stages.all Stage.sources = true := by decide +kernel
  exact Schedule.checked_valid (line_sites adx) (by rw [line_plan_exact]; exact read)

#print axioms space
#print axioms alignment
#print axioms line_checked

end Crypto.BlsMillerAdd.X86_64
