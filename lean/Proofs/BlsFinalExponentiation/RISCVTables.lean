import Proofs.BlsFinalExponentiation.RISCVPools

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Frobenius.ARM64.TableSnapshot (read64 read16)
open Crypto.BlsFp12Frobenius (lane_valid lane_inside)
open Crypto.BlsFp6Neg (fp2_bytes_agree)

variable {start s : CPU} {m n : Arm64.Memory}

open Crypto.BlsFp12Frobenius.RISCV64 (Table positionAddr positions IndexContents) in
theorem Agree.frobenius (agree : Agree start m n) (pc : s.pc = (frobeniusAnchor start).pc)
    (t : BlsFp12Frobenius.RISCV64.FinalTables s n) : BlsFp12Frobenius.RISCV64.FinalTables s m := by
  have eq (i : Table) : Stable m n (i.region s.pc) := fun p hit => agree p (.frobenius pc i hit)
  refine ⟨t.negateAligned,t.tableValid,?_,?_,?_,t.poolAlign,?_,?_,t.powersAligned⟩
  · intro i
    exact (fp2_bytes_agree _ _ (lane_valid (t.tableValid .powers) i)
      (fun p hit => eq .powers p (lane_inside (t.tableValid .powers) i p hit))).trans (t.powersValue i)
  · intro i
    have fit : (Region.mk (positions s.pc) 24).Valid := t.tableValid .positions
    have a : 4 * i.val + 2 ≤ (Region.mk (positions s.pc) 24).bytes := by change _ ≤ 24; omega
    have b : 4 * i.val + 2 + 2 ≤ (Region.mk (positions s.pc) 24).bytes := by change _ ≤ 24; omega
    have loc : positions s.pc + BitVec.ofNat 64 (4 * i.val + 2) = positionAddr s.pc i + 2#64 := by
      simp only [positionAddr, BitVec.ofNat_add, BitVec.add_assoc]
    have v := read16 fit (eq .positions) _ b
    change m.read16 (positions s.pc + BitVec.ofNat 64 (4 * i.val + 2)) =
      n.read16 (positions s.pc + BitVec.ofNat 64 (4 * i.val + 2)) at v
    rw [loc] at v
    exact ⟨(read16 fit (eq .positions) _ a).trans (t.offsets i).offset,v.trans (t.offsets i).degree⟩
  · exact ((eq .negPool).words (t.tableValid _) (le_refl _)).trans t.negModulus
  · intro op
    exact ((eq (.pool op)).words (t.tableValid _) (by cases op <;> exact of_decide_eq_true rfl)).trans (t.modulus op)
  · exact ((eq (.pool .multiply)).word48 (t.tableValid _) (Nat.le_refl 56)).trans t.inverse

theorem Tables.keep (t : Tables start n) (agree : Agree start m n) : Tables start m := by
  refine ⟨t.valid,t.ram,t.aligned,?_,fun s pc => agree.inverse pc (t.inv s pc),
    fun s pc => agree.multiply pc (t.mul s pc),?_,fun s pc => agree.frobenius pc (t.frob s pc),
    fun s pc => agree.power pc (t.pow s pc)⟩
  · intro e
    have same : Stable m n ⟨tableBase start,24⟩ := fun p hit => agree p (.exponent hit)
    exact (read64 t.valid same e.offset (by change _ ≤ 24; cases e <;> decide)).trans (t.exponents e)
  · intro u pc
    have c := t.conj u pc
    have same : Stable m n (BlsFp12Conjugate.RISCV64.constants u) := fun p hit => agree p (.conjugate pc hit)
    exact ⟨c.poolAligned,c.constantsValid,(same.words c.constantsValid (le_refl _)).trans c.modulus⟩

end Crypto.BlsFinalExponentiation.RISCV64
