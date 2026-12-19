import Proofs.BlsCoreVerifyPoint.RISCVLinked
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsCoreVerifyPoint.RISCV64
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Keccak256 (instructionAt)

def safeTarget (op : Op) := decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5)

theorem wrapper_certificate :
    (decoded.getD []).all (fun site => safeTarget site.2) = true := by decide +kernel

theorem target_safe {off op} (h : decodeAt off = some op) :
    op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := by
  change instructionAt decoded off = some op at h
  unfold instructionAt at h
  obtain ⟨sites,scanned,found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry,selected,exactOp⟩ := Option.bind_eq_some_iff.mp found
  have ok := wrapper_certificate
  rw [scanned] at ok
  have valid : safeTarget entry.2 = true := List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some selected)
  rw [← Option.some.inj exactOp]
  exact of_decide_eq_true valid

theorem Replay.platform {base s t events} (walk : Replay base s events t) (img : CodeLoadedAt base s) :
    t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4 := by
  induction walk with
  | nil => exact ⟨rfl,rfl⟩
  | @step s t op events fetched grants tail ih =>
    have h := fetched
    unfold fetch at h
    obtain ⟨code,decoded,_⟩ := Option.bind_eq_some_iff.mp h
    have pos : s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat := by
      rw [BitVec.ofNat_toNat]
      bv_omega
    have eq := Option.some.inj ((fetch_loaded img pos (BitVec.isLt _) decoded).symm.trans fetched)
    subst code
    obtain ⟨gp,tp⟩ := target_safe decoded
    obtain ⟨x,y⟩ := ih (img.after_step grants)
    exact ⟨x.trans (op.keeps_register s _ gp),y.trans (op.keeps_register s _ tp)⟩

#print axioms wrapper_certificate
#print axioms target_safe
#print axioms Replay.platform

end Crypto.BlsCoreVerifyPoint.RISCV64
