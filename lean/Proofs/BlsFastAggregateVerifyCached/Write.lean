import Proofs.BlsFastAggregateVerifyCached.Memory
import Proofs.BlsFastAggregateVerifyCached.Walk

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsKeyCacheFill (Request Entry Updated PointResult Apart writeKeyFirst writeKeyLast
  write_first_updated write_last_updated)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory} {keys : KeyTable} {old : Cache} {i : Nat}

theorem Space.apart (v : Space l k msg dst) (h : l.table.reads i) :
    Apart (l.table.single i) k.full := by
  have a := v.valid.table.afterList
  have b := v.valid.table.listFits
  have c := v.valid.table.listValid
  refine ⟨fun p hit => v.cache p ⟨hit.2,hit.1⟩,?_⟩
  intro p read stack
  rcases read with ((first|count|header)|⟨j,active,input⟩)
  · exact v.list p ⟨stack,regionSlice_inside _ 8 8 c (by omega) p first⟩
  · exact v.list p ⟨stack,regionSlice_inside _ 16 8 c (by omega) p count⟩
  · exact v.cache p ⟨stack,v.valid.table.header_in p header⟩
  · obtain rfl := (Table.active h.2).mp active
    exact v.key _ h p ⟨stack,input⟩

def temporary (k : Stack) : Region := ⟨k.body+144#64,144⟩

theorem Space.temp (v : Space l k msg dst) :
    (temporary k).Valid ∧ Within (temporary k) k.localFrame := by
  have fit : 144 + 144 ≤ k.localFrame.bytes := v.localRoom
  exact ⟨regionSlice_valid _ _ _ v.local_valid fit,regionSlice_inside _ _ _ v.local_valid fit⟩

theorem Space.temp_xy (v : Space l k msg dst) :
    (⟨(temporary k).base,96⟩ : Region).Valid ∧
    Within (⟨(temporary k).base,96⟩ : Region) k.full := by
  have fit : 144 + 96 ≤ k.localFrame.bytes := by
    change 144 + 96 ≤ k.own
    have := v.localRoom
    omega
  exact ⟨regionSlice_valid _ _ _ v.local_valid fit,
    fun p h => Stack.local_in v.room p (regionSlice_inside _ _ _ v.local_valid fit p h)⟩

/-- On x86 and RISC-V the key is stored first. On ARM the tag and any point
    coordinates precede the key. The caller owns the entry across a miss. -/
def store (first : Bool) (t : Table) (i : Nat) (k : Stack) (m : Arm64.Memory) (status : Address) :=
  (if first then writeKeyFirst else writeKeyLast) (t.single i) i m (temporary k).base status

theorem Space.store (v : Space l k msg dst) (h : l.table.reads i)
    (e : l.table.Encoding keys old m) (miss : ¬(old i).hit (keys i))
    (result : PointResult (l.table.single i) i m (temporary k).base) (first : Bool) :
    Updated (l.table.single i) k.full i m
      (Crypto.BlsFastAggregateVerifyCached.store first l.table i k m (BlsKeyValidatePoint.status (keys i))) := by
  have a := v.valid.table.single h
  have b := (Table.active h.2).mpr rfl
  rw [← e.key _ h,← e.slot _ h.2] at miss
  rw [← e.key _ h]
  cases first
  · exact write_last_updated a b miss result
  · exact write_first_updated a b (v.apart h) v.temp_xy.1 v.temp_xy.2 miss result

theorem Space.written (v : Space l k msg dst) (h : l.table.reads i)
    (e : l.table.Encoding keys old m) (miss : ¬(old i).hit (keys i))
    (result : PointResult (l.table.single i) i m (temporary k).base) (first : Bool) :
    l.table.Encoding keys (updated keys old i)
      (Crypto.BlsFastAggregateVerifyCached.store first l.table i k m (BlsKeyValidatePoint.status (keys i))) :=
  e.update v.valid.table h v.cache v.list v.key (v.store h e miss result first)

theorem skipped {t : Table} (e : t.Encoding keys old m) (hit : (old i).hit (keys i)) :
    t.Encoding keys (updated keys old i) m := by
  rw [updated_hit hit]
  exact e

#print axioms Space.apart
#print axioms Space.temp
#print axioms Space.temp_xy
#print axioms Space.store
#print axioms Space.written
#print axioms skipped

end Crypto.BlsFastAggregateVerifyCached
