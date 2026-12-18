import Proofs.BlsHashToG2Point.Initialize

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 430000
open Crypto.Baseline (Address Region)
open Crypto.BlsXmd.ARM64 (Same addr addr_add Holds)
open Crypto.BlsFpFromBytes64 (inputAt representative)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

variable {l : Layout} {m n : Arm64.Memory} {i j : Fin 4}

/-- The frame property needed between neighboring instructions or calls.
    Any writes within the child stack are outside the parent workspace. -/
def Keeps (l : Layout) (m n : Arm64.Memory) (d : Block) : Prop :=
  ∀ p, l.work.Contains p → ¬(l.area d).Contains p → n.cells p = m.cells p

theorem Keeps.same {b c : Block} (h : Keeps l m n c) (v : l.Valid)
    (sep : (l.area b).Disjoint (l.area c)) : Same m n (l.area b) :=
  fun p hit => h p (v.inside _ _ hit) (fun other => sep p ⟨hit,other⟩)

def Layout.bytes (l : Layout) := uniform l.msg l.dst

def Layout.fieldAt (l : Layout) (i : Fin 4) := Crypto.BlsHashToG2Point.field l.bytes (64 * Fin.val i)

def Layout.param (l : Layout) (i : Fin 2) := parameter l.bytes i

def Layout.lane (l : Layout) (m : Arm64.Memory) (i : Fin 4) :=
  (readWords m (l.addr (.limb i))).value = representative (l.fieldAt i)

structure Fields (l : Layout) (m : Arm64.Memory) (k : Nat) : Prop where
  payload : Holds m (addr l.work.base 32) l.bytes
  lanes : ∀ j : Fin 4, j.val < k → l.lane m j

theorem Fields.start {v : Crypto.Reference.ByteList}
    (offset : v.offset = 24) (ref : BlsXmd.reference l.msg l.dst 256 = .ok v.bytes)
    (h : HMACSHA256.EncodedByteList m (l.addr .buffer) v) : Fields l m 0 := by
  refine ⟨?_,fun _ hit => False.elim (Nat.not_lt_zero _ hit)⟩
  have data := xmd_bytes (msg := l.msg) (dst := l.dst) v offset ref h
  change Holds m (addr (addr l.work.base 8) 24) l.bytes at data
  rw [addr_add] at data
  exact data

theorem Layout.Valid.lane_same (v : l.Valid) (h : Same m n (l.area (.limb j))) :
    readWords n (l.addr (.limb j)) = readWords m (l.addr (.limb j)) := by
  apply words_from_read
  intro k
  have same := h.word (v.area _) (8*k.val) (by change 8*k.val + 8 ≤ 48; omega)
  change n.read64 (l.addr (.limb j) + BitVec.ofNat 64 (8*k.val)) =
    m.read64 (l.addr (.limb j) + BitVec.ofNat 64 (8*k.val)) at same
  rw [same]
  fin_cases k <;> simp [readWords,nthWord,BitVec.add_zero]

theorem Layout.Valid.limb_apart (v : l.Valid) (ne : i ≠ j) :
    (l.area (.limb i)).Disjoint (l.area (.limb j)) := by
  have order : (Block.limb i).offset + 48 ≤ (Block.limb j).offset ∨
      (Block.limb j).offset + 48 ≤ (Block.limb i).offset := by
    have different : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp only [Block.offset]
    split_ifs <;> omega
  rcases order with left | right
  · exact v.ordered left
  · exact fun p hit => v.ordered (b := .limb j) (c := .limb i) right p ⟨hit.2,hit.1⟩

theorem Fields.next (v : l.Valid) (h : Fields l m i.val)
    (keep : Keeps l m n (.limb i))
    (out : (readWords n (l.addr (.limb i))).value =
      representative (BlsFpFromBytes64.reference (inputAt m (l.addr (.chunk i))))) :
    Fields l n (i.val+1) := by
  have same := keep.same (b := .buffer) v (v.ordered (by
    simp only [Block.offset,Block.bytes]; split_ifs <;> omega))
  have data := h.payload
  have addrEq : addr l.work.base 32 = addr (l.area .buffer).base 24 := by
    change addr l.work.base 32 = addr (addr l.work.base 8) 24
    rw [addr_add]
  refine ⟨?_,?_⟩
  · rw [addrEq] at data ⊢
    exact same.bytes (v.area _) data (by change 24 + (uniform l.msg l.dst).size ≤ 280; rw [uniform_size])
  · intro j hit
    by_cases eq : j = i
    · subst j
      apply decoded_field (msg := l.msg) (dst := l.dst) (base := addr l.work.base 32) (n := n) (out := l.addr (.limb i)) h.payload i
      rw [addr_add]
      exact out
    · unfold Layout.lane
      rw [v.lane_same (keep.same v (v.limb_apart eq))]
      have different : j.val ≠ i.val := fun h => eq (Fin.ext h)
      exact h.lanes j (by omega)

def Layout.ready (l : Layout) (m : Arm64.Memory) (i : Fin 2) :=
  (readFp2 m (l.addr (.u i))).values = fromFp2 (l.param i)

theorem Fields.ready (h : Fields l m 4) (k : Fin 2) : l.ready m k := by
  let lo : Fin 4 := ⟨k.val*2,by omega⟩
  let hi : Fin 4 := ⟨k.val*2+1,by omega⟩
  have low : l.addr (.limb lo) = l.addr (.u k) := by
    dsimp [lo]
    fin_cases k <;> rfl
  have high : l.addr (.limb hi) = l.addr (.u k)+48#64 := by
    dsimp [hi]
    fin_cases k <;> simp [ Layout.addr,Layout.area,Block.offset,HMACSHA256.regionSlice,
      BitVec.add_assoc]
  have a := h.lanes lo lo.isLt
  have b := h.lanes hi hi.isLt
  unfold Layout.lane at a b
  rw [low] at a
  rw [high] at b
  exact read_parameter (m := m) (base := l.addr (.u k)) (bytes := l.bytes) k a b

#print axioms Keeps.same
#print axioms Fields.start
#print axioms Layout.Valid.lane_same
#print axioms Layout.Valid.limb_apart
#print axioms Fields.next
#print axioms Fields.ready

end Crypto.BlsHashToG2Point
