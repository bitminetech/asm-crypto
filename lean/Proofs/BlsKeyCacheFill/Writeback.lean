import Proofs.BlsKeyCacheFill.Patch

namespace Crypto.BlsKeyCacheFill

open Crypto.Baseline (Address Region)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {r : Request} {i : Nat} {m n : Arm64.Memory} {stack : Region} {src : Address}

/-- The caller's point temporary after the return from key validation. -/
def PointResult (r : Request) (i : Nat) (m : Arm64.Memory) (src : Address) : Prop :=
  ∀ q, BlsKeyValidatePoint.reference (r.keyAt m i) = some q → readPoint m src = q

def writeKeyLast (r : Request) (i : Nat) (m : Arm64.Memory) (src status : Address) :=
  putKey r i (if status = 0#64 then putTag r i 1 (putPoint r i src m) else putTag r i 2 m)

def writeKeyFirst (r : Request) (i : Nat) (m : Arm64.Memory) (src status : Address) :=
  if status = 0#64 then putTag r i 1 (putPoint r i src (putKey r i m))
  else putTag r i 2 (putKey r i m)

theorem Outside.key (h : Outside (r.slot i) m n) (v : r.Valid) (hi : r.active i) :
    r.keyAt n i = r.keyAt m i :=
  v.key_eq hi (fun p hp => h p (fun e => v.keysApart i hi p ⟨hp,v.slot_inside hi p e⟩))

theorem Outside.point (h : Outside (r.slot i) m n) (v : r.Valid) (hi : r.active i)
    (apart : Apart r stack) (temp : (⟨src,96⟩ : Region).Valid)
    (inside : ∀ p, (⟨src,96⟩ : Region).Contains p → stack.Contains p) :
    (readPoint n src).x = (readPoint m src).x ∧ (readPoint n src).y = (readPoint m src).y := by
  have field (off : Nat) (fits : off + 48 ≤ 96) :
      readWords n (src + BitVec.ofNat 64 off) = readWords m (src + BitVec.ofNat 64 off) := by
    apply words_of_same_cells (regionSlice ⟨src,96⟩ off 48) (regionSlice_valid _ _ _ temp fits) le_rfl
    intro p hp
    exact h p (fun e => apart.1 p ⟨v.slot_inside hi p e,inside p (regionSlice_inside _ _ _ temp fits p hp)⟩)
  have x : readWords n src = readWords m src := by simpa using field 0 (by decide)
  simp only [readPoint,x,field 48 (by decide),and_self]

theorem putKey_slot (v : r.Valid) (hi : r.active i) :
    Outside (r.slot i) m (putKey r i m) := (putKey_outside v hi).slot v hi (by decide)

theorem putPoint_slot (v : r.Valid) (hi : r.active i) (src : Address) :
    Outside (r.slot i) m (putPoint r i src m) := (putPoint_outside v hi src).slot v hi (by decide)

theorem putTag_slot (v : r.Valid) (hi : r.active i) (tag : Word) :
    Outside (r.slot i) m (putTag r i tag m) := (putTag_outside v hi tag).slot v hi (by decide)

theorem write_last_outside (v : r.Valid) (hi : r.active i) (src status : Address) :
    Outside (r.slot i) m (writeKeyLast r i m src status) := by
  unfold writeKeyLast
  split
  · exact ((putPoint_slot v hi src).chain (putTag_slot v hi 1)).chain (putKey_slot v hi)
  · exact (putTag_slot v hi 2).chain (putKey_slot v hi)

theorem write_first_outside (v : r.Valid) (hi : r.active i) (src status : Address) :
    Outside (r.slot i) m (writeKeyFirst r i m src status) := by
  unfold writeKeyFirst
  split
  · exact ((putKey_slot v hi).chain (putPoint_slot v hi src)).chain (putTag_slot v hi 1)
  · exact (putKey_slot v hi).chain (putTag_slot v hi 2)

theorem write_last_updated (v : r.Valid) (hi : r.active i)
    (miss : ¬(r.entryAt m i).hit (r.keyAt m i)) (result : PointResult r i m src) :
    Updated r stack i m (writeKeyLast r i m src (BlsKeyValidatePoint.status (r.keyAt m i))) := by
  refine ⟨?_,fun p _ => write_last_outside v hi _ _ p⟩
  rw [fill,if_neg miss,writeKeyLast,BlsKeyValidatePoint.status,checked]
  cases h : BlsKeyValidatePoint.reference (r.keyAt m i) with
  | none =>
    have k := (putTag_slot (m := m) v hi 2).key v hi
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rw [if_neg (by decide : (5 : Word) ≠ 0#64)]
    rw [entry_key v hi,entry_tag v hi,k]
  | some p =>
    have k := ((putPoint_slot (m := m) v hi src).chain (putTag_slot v hi 1)).key v hi
    simp only [Option.isSome_some,↓reduceIte]
    rw [if_pos (by rfl : (0 : Word) = 0#64)]
    rw [entry_key v hi,entry_tag v hi,entry_point v hi,k,result p h]

theorem write_first_updated (v : r.Valid) (hi : r.active i)
    (apart : Apart r stack) (temp : (⟨src,96⟩ : Region).Valid)
    (inside : ∀ p, (⟨src,96⟩ : Region).Contains p → stack.Contains p)
    (miss : ¬(r.entryAt m i).hit (r.keyAt m i)) (result : PointResult r i m src) :
    Updated r stack i m (writeKeyFirst r i m src (BlsKeyValidatePoint.status (r.keyAt m i))) := by
  refine ⟨?_,fun p _ => write_first_outside v hi _ _ p⟩
  rw [fill,if_neg miss,writeKeyFirst,BlsKeyValidatePoint.status,checked]
  cases h : BlsKeyValidatePoint.reference (r.keyAt m i) with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rw [if_neg (by decide : (5 : Word) ≠ 0#64)]
    rw [entry_tag v hi,entry_key v hi]
  | some p =>
    obtain ⟨x,y⟩ := (putKey_slot (m := m) v hi).point v hi apart temp inside
    simp only [Option.isSome_some,↓reduceIte]
    rw [if_pos (by rfl : (0 : Word) = 0#64)]
    rw [entry_tag v hi,entry_point v hi,entry_key v hi,x,y,result p h]

end Crypto.BlsKeyCacheFill
