import Proofs.BlsFastAggregateVerifyCached.Child

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsHashToG2Point (Retained Input)
open Crypto.BlsG1Double (pointValue pointRegion)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlices_disjoint)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (G1 Fp)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m u n : Arm64.Memory} {keys : KeyTable} {old : Cache} {p : G1 Fp} {i : Nat}

open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsKeyCacheFill (PointResult Outside write_last_outside write_first_outside
  writeKeyFirst writeKeyLast putPoint putKey putTag)
open Crypto.BlsPairingCheck (keep_word)

theorem copy_access (m : Arm64.Memory) (out src : Address) (count : Nat) :
    Retained m (copyWords m out src count) := by
  unfold copyWords
  induction count with
  | zero => exact .refl _
  | succ j ih => exact ih.trans (.store _ _ _)

theorem store_access (m : Arm64.Memory) (t : Table) (k : Stack) (i : Nat)
    (status : Address) (first : Bool) : Retained m (store first t i k m status) := by
  cases first
  · change Retained m (writeKeyLast _ _ _ _ _)
    unfold writeKeyLast putKey putPoint putTag
    split
    · exact ((copy_access _ _ _ 12).trans (.store _ _ _)).trans (copy_access _ _ _ 6)
    · exact (Retained.store _ _ _).trans (copy_access _ _ _ 6)
  · change Retained m (writeKeyFirst _ _ _ _ _)
    unfold writeKeyFirst putKey putPoint putTag
    split
    · exact ((copy_access _ _ _ 6).trans (copy_access _ _ _ 12)).trans (.store _ _ _)
    · exact (copy_access _ _ _ 6).trans (.store _ _ _)

variable (v : Space l k msg dst) (h : l.table.reads i)
include v h

theorem Space.store_outside (first : Bool) (status : Address) :
    Outside (l.table.slot i) m (Crypto.BlsFastAggregateVerifyCached.store first l.table i k m status) := by
  have a := v.valid.table.single h
  have b := (Table.active h.2).mpr rfl
  cases first
  · exact write_last_outside a b _ _
  · exact write_first_outside a b _ _

theorem Space.store_stack (first : Bool) (status : Address) :
    Unchanged m (Crypto.BlsFastAggregateVerifyCached.store first l.table i k m status) k.full :=
  fun x hx => v.store_outside h first status x
    (fun j => v.cache x ⟨hx,v.valid.table.slot_inside h.2 x j⟩)

theorem SumState.stored (d : SumState l k m keys old p u) (miss : ¬(old i).hit (keys i))
    (result : PointResult (l.table.single i) i u (temporary k).base) (first : Bool) :
    SumState l k m keys (updated keys old i) p
      (Crypto.BlsFastAggregateVerifyCached.store first l.table i k u (BlsKeyValidatePoint.status (keys i))) := by
  have away := v.store_outside (m := u) h first (BlsKeyValidatePoint.status (keys i))
  have stack := v.store_stack (m := u) h first (BlsKeyValidatePoint.status (keys i))
  refine ⟨?_,v.written h d.table miss result first,?_,d.effect.trans ⟨store_access _ _ _ _ _ _,?_⟩⟩
  · exact (BlsAggregateKeys.point_agrees _ _ _ v.acc
      (fun x hit => stack x (Stack.local_in v.room x (v.point_in x hit)))).trans d.acc
  · exact (keep_word (fun x hx => away x
      (fun j => v.valid.cacheOut x ⟨v.valid.table.slot_inside h.2 x j,hx⟩)) v.valid.output).trans d.zero
  · exact fun x _ outside _ _ => away x (fun j => outside ⟨i,h,j⟩)

#print axioms copy_access
#print axioms store_access
#print axioms Space.store_outside
#print axioms Space.store_stack
#print axioms SumState.stored

end Crypto.BlsFastAggregateVerifyCached
