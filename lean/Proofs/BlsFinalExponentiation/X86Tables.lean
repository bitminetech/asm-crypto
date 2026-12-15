import Proofs.BlsFinalExponentiation.X86Pools

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Frobenius (laneAddr)
open Crypto.BlsFp12Frobenius.X86_64 (Table positionAddr positions load16 powers)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.X86_64 (byteView)

variable [FeatureProfile] {start s : Cpu} {m n : Mem}

theorem Agree.frobenius (agree : Agree start m n) (pc : s.rip = (frobeniusAnchor start).rip)
    (t : BlsFp12Frobenius.X86_64.FinalTables s n) : BlsFp12Frobenius.X86_64.FinalTables s m := by
  have eq (i : Table) : Stable m n (i.region s.rip) := fun p hit => agree p (.frobenius pc i hit)
  refine ⟨t.tableValid,?_,?_,?_,?_,?_,t.powersAligned,t.negReturn,t.mulReturn⟩
  · intro i
    rw [← t.powersValue i]
    have first := (eq .powers).limbsAt (t.tableValid _) (96 * i.val) (by change _ ≤ 576; omega)
    have last := (eq .powers).limbsAt (t.tableValid _) (96 * i.val + 48) (by change _ ≤ 576; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at last
    simp only [Table.region, limbs_view] at first last
    simp only [readFp2, laneAddr, first, last]
  · intro i
    have same (j : Nat) (fits : j < 4) :
        m.read (positionAddr s.rip i + BitVec.ofNat 64 j) = n.read (positionAddr s.rip i + BitVec.ofNat 64 j) := by
      apply eq .positions
      rw [positionAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (t.tableValid .positions) _ (by change _ < 24; omega)
    have zero : m.read (positionAddr s.rip i) = n.read (positionAddr s.rip i) := by simpa using same 0 (by decide)
    have left : load16 m (positionAddr s.rip i) = load16 n (positionAddr s.rip i) :=
      congrArg₂ BitVec.append (same 1 (by decide)) zero
    have right : load16 m (positionAddr s.rip i + 2#64) = load16 n (positionAddr s.rip i + 2#64) := by
      unfold load16
      rw [BitVec.add_assoc]
      exact congrArg₂ BitVec.append (same 3 (by decide)) (same 2 (by decide))
    exact ⟨left.trans (t.offsets i).offset, right.trans (t.offsets i).degree⟩
  · exact ((eq .negPool).words (t.tableValid _) (le_refl _)).trans t.negModulus
  · intro op
    exact ((eq (.pool op)).words (t.tableValid _) (pool_room _ _ _)).trans (t.modulus op)
  · exact ((eq (.pool .multiply)).word48 (t.tableValid _) (pool_large _ _)).trans t.inverse

theorem Tables.keep (t : Tables start n) (agree : Agree start m n) : Tables start m := by
  refine ⟨t.valid,t.aligned,?_,fun s pc => agree.inverse pc (t.inv s pc),
    fun s pc => agree.multiply pc (t.mul s pc),?_,fun s pc => agree.frobenius pc (t.frob s pc),
    fun s pc => agree.power pc (t.pow s pc)⟩
  · intro e
    have same : Stable m n ⟨tableBase start,24⟩ := fun p hit => agree p (.exponent hit)
    exact (same.word t.valid e.offset (by change _ ≤ 24; cases e <;> decide)).trans (t.exponents e)
  · intro s pc
    have c := t.conj s pc
    have same : Stable m n (BlsFp12Conjugate.X86_64.constants s) := fun p hit => agree p (.conjugate pc hit)
    exact ⟨c.poolAligned,c.callTarget,c.childTargets,c.childLinks,c.resumeCanonical,c.constantsValid,
      (same.words c.constantsValid (le_refl _)).trans c.modulus⟩

end Crypto.BlsFinalExponentiation.X86_64
