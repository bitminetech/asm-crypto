import Proofs.Secp256k1Sign.MacHeader

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords)
open Crypto.ARM64.Imported (write64_cells_outside cells_write8_outside read8_write8)
open EthLib.Cryptography.Hash.Hmac (hmac_size hmac32)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac
set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

theorem BytesAt.transport {m n : Memory} {p : BitVec 64} {b : ByteArray} (h : BytesAt m p b)
    (same : ∀ i : Fin b.size, n.cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val)) : BytesAt n p b := by
  intro i
  rw [← h i]
  unfold Memory.read8
  rw [same i]

theorem BytesAt.append {m : Memory} {p : BitVec 64} {a b : ByteArray} (h : BytesAt m p a)
    (g : BytesAt m (p + BitVec.ofNat 64 a.size) b) : BytesAt m p (a ++ b) := by
  intro i
  have hi : i.val < a.size + b.size := i.isLt.trans_eq (ByteArray.size_append ..)
  rw [getElem!_pos (a ++ b) i.val i.isLt]
  change _ = ((a ++ b).data[i.val]'i.isLt).toBitVec
  simp only [ByteArray.data_append]
  by_cases lt : i.val < a.size
  · have eq := h ⟨i.val,lt⟩
    simp only [getElem!_pos a i.val lt] at eq
    rw [Array.getElem_append_left (show i.val < a.data.size from lt)]
    exact eq
  · have le : a.data.size ≤ i.val := by simpa using Nat.le_of_not_lt lt
    have sub : i.val - a.size < b.size := by omega
    have eq := g ⟨i.val - a.size,sub⟩
    simp only [getElem!_pos b (i.val - a.size) sub,BitVec.add_assoc,← BitVec.ofNat_add,
      Nat.add_sub_of_le (Nat.le_of_not_lt lt)] at eq
    rw [Array.getElem_append_right le]
    exact eq

/-- Only the seed uses the 64 bytes after the separator. In the loop
    the tail is empty and the saved signature may change independently. -/
structure MacState (m : Memory) (sp : BitVec 64) (k v tail : ByteArray) : Prop where
  keySize : k.size = 32
  valueSize : v.size = 32
  tailSize : tail.size ≤ 64
  size : m.read64 sp = 56#64
  offset : m.read64 (sp + 8#64) = 24#64
  count : m.read64 (sp + 16#64) = 32#64
  key : BytesAt m (sp + 24#64) k
  total : m.read64 (sp + 64#64) = 128#64
  start : m.read64 (sp + 72#64) = 24#64
  value : BytesAt m (sp + 88#64) v
  suffix : BytesAt m (sp + 121#64) tail

variable {m n : Memory} {sp : BitVec 64} {k v tail : ByteArray}

def Retained (m n : Memory) (sp : BitVec 64) (tail : ByteArray) (key value : Bool) : Prop :=
  ∀ i : Nat, (i < 24 ∨ (key = true ∧ 24 ≤ i ∧ i < 56) ∨
     (64 ≤ i ∧ i < 80) ∨ (value = true ∧ 88 ≤ i ∧ i < 120) ∨
     (121 ≤ i ∧ i < 121 + tail.size)) →
    n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i)

theorem MacState.refresh (h : MacState m sp k v tail)
    {a b : ByteArray} (ha : a.size = 32) (hb : b.size = 32)
    (same : Retained m n sp tail false false)
    (key : BytesAt n (sp + 24#64) a) (val : BytesAt n (sp + 88#64) b) :
    MacState n sp a b tail := by
  refine ⟨ha,hb,h.tailSize,?_,?_,?_,key,?_,?_,val,h.suffix.transport ?_⟩
  · rw [← h.size]
    apply read64_eq_of_cells
    intro i
    exact same _ (Or.inl (by omega))
  · rw [← h.offset]
    apply read64_eq_of_cells
    intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (8 + i.val) (by left;omega)
  · rw [← h.count]
    apply read64_eq_of_cells
    intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (16 + i.val) (by left;omega)
  · rw [← h.total]
    apply read64_eq_of_cells
    intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (64 + i.val) (by right;right;left;omega)
  · rw [← h.start]
    apply read64_eq_of_cells
    intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (72 + i.val) (by right;right;left;omega)
  · intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (121 + i.val) (by right;right;right;right;omega)

theorem MacState.transport (h : MacState m sp k v tail)
    (same : Retained m n sp tail true true) : MacState n sp k v tail := by
  refine h.refresh h.keySize h.valueSize ?_ (h.key.transport ?_) (h.value.transport ?_)
  · intro i hi
    apply same
    simp at hi ⊢
    tauto
  · intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (24 + i.val) (by have := h.keySize;right;left;exact ⟨rfl,by omega⟩)
  · intro i
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using same (88 + i.val) (by have := h.valueSize;right;right;right;left;exact ⟨rfl,by omega⟩)

private theorem same_word (m : Memory) (p x : BitVec 64) :
    (m.write64 p x).read64 p = x := by
  simpa only [writeWords, Nat.mul_zero,BitVec.add_zero] using
    writeWords_word m p (fun _ => x) 1 0 (by decide) (by decide)

theorem MacState.prepare (h : MacState m sp k v tail) (kind : HeaderKind) (sep len : BitVec 64) :
    MacState (prepareMac kind m sp sep len) sp k v tail := by
  apply h.transport
  intro i hi
  have limit := h.tailSize
  simp at hi
  unfold prepareMac
  rw [write64_cells_outside _ _ _ _ (by bv_omega),write64_cells_outside _ _ _ _ (by bv_omega)]
  split
  · exact cells_write8_outside _ _ _ _ (by bv_omega)
  · rfl

def macMessage (kind : HeaderKind) (v tail : ByteArray) (sep : BitVec 64) :=
  if kind = .value then v else v ++ ⟨#[UInt8.ofBitVec (sep.setWidth 8)]⟩ ++ tail

theorem separator_byte (kind : HeaderKind) (sep len : BitVec 64)
    (first : kind = .initial → m.read8 (sp + 120#64) = sep.setWidth 8)
    (needs : kind ≠ .value) :
    (prepareMac kind m sp sep len).read8 (sp + 120#64) = sep.setWidth 8 := by
  let pre := if kind = .update then m.write8 (sp + 120#64) (sep.setWidth 8) else m
  have same : (prepareMac kind m sp sep len).read8 (sp + 120#64) = pre.read8 (sp + 120#64) := by
    unfold prepareMac Memory.read8
    rw [write64_cells_outside _ _ _ _ (by bv_omega),write64_cells_outside _ _ _ _ (by bv_omega)]
  rw [same]
  unfold pre
  cases kind
  · exact first rfl
  · simp [read8_write8]
  · contradiction

theorem MacState.ready (h : MacState m sp k v tail) (kind : HeaderKind) (sep len : BitVec 64)
    (first : kind = .initial → m.read8 (sp + 120#64) = sep.setWidth 8)
    (size : kind.lengthWord len = BitVec.ofNat 64 (macMessage kind v tail sep).size) :
    let c : Mac := ⟨k, macMessage kind v tail sep⟩
    MacFrame (prepareMac kind m sp sep len) sp c ∧ c.Valid := by
  let u := prepareMac kind m sp sep len
  have a := h.prepare kind sep len
  have st : u.read64 (sp + 80#64) = kind.lengthWord len := by
    unfold u prepareMac
    refine Eq.trans ?_ (same_word (if kind = .update then m.write8 (sp + 120#64) (sep.setWidth 8) else m)
      (sp + 80#64) (kind.lengthWord len))
    apply read64_eq_of_cells
    intro i
    exact write64_cells_outside _ _ _ _ (by have := i.isLt; bv_omega)
  have payload : BytesAt u (sp + 88#64) (macMessage kind v tail sep) := by
    unfold macMessage
    split
    · exact a.value
    · rename_i needs
      apply BytesAt.append
      · apply a.value.append
        rw [h.valueSize,BitVec.add_assoc]
        intro i
        have zero : i.val = 0 := by have : i.val < 1 := i.isLt; omega
        rw [zero]
        simpa using separator_byte kind sep len first needs
      · simp only [ByteArray.size_append,h.valueSize,BitVec.add_assoc]
        exact a.suffix
  refine ⟨mac_frame a.size a.offset a.count h.keySize a.key a.total a.start
    (st.trans size) payload (same_word _ _ _), Mac.valid _ h.keySize ?_⟩
  change (macMessage kind v tail sep).size ≤ 97
  have := h.tailSize
  unfold macMessage
  split
  · rw [h.valueSize]; decide
  · simp [h.valueSize]
    omega

theorem MacState.forget (h : MacState m sp k v tail) : MacState m sp k v ByteArray.empty := by
  refine ⟨h.keySize,h.valueSize,by decide,h.size,h.offset,h.count,h.key,h.total,h.start,h.value,?_⟩
  intro i
  exact Fin.elim0 i

theorem MacState.keep (h : MacState m sp k v tail)
    (same : ∀ i : Nat, i < 121 + tail.size →
      n.cells (sp + BitVec.ofNat 64 i) = m.cells (sp + BitVec.ofNat 64 i)) :
    MacState n sp k v tail := by
  apply h.transport
  intro i hi
  apply same
  simp at hi
  omega

open Crypto.ARM64.Imported (memoryBytes32)

theorem MacState.save (h : MacState m sp k v tail) (c : Mac) (key : Bool)
    (out : memoryBytes32 m (sp + 392#64) = (hmac32 c.k c.m).map UInt8.toBitVec) :
    MacState (copyTag m sp key) sp (if key then c.tag else k) (if key then v else c.tag) tail := by
  have written := tag_bytes _ _ c ((tag_copied m sp key).trans out)
  have hk := h.keySize
  have hv := h.valueSize
  have ht := h.tailSize
  have tag : c.tag.size = 32 := hmac_size _ _
  cases key
  · refine h.refresh (a := k) (b := c.tag) hk tag ?_ (h.key.transport ?_) written
    · intro i hi
      simp at hi
      apply tag_outside
      simp only [Bool.false_eq_true,if_false]
      bv_omega
    · intro i
      apply tag_outside
      simp only [Bool.false_eq_true,if_false]
      have := i.isLt
      bv_omega
  · refine h.refresh (a := c.tag) (b := v) tag hv ?_ written (h.value.transport ?_)
    · intro i hi
      simp at hi
      apply tag_outside
      simp only [if_true]
      bv_omega
    · intro i
      apply tag_outside
      simp only [if_true]
      have := i.isLt
      bv_omega

/-- The HMAC child can modify its scratch, output, and private stack.
    The signer needs only the input prefix and the tag on return. -/
theorem MacState.after_call (h : MacState m sp k v tail) (kind : HeaderKind) (sep len : BitVec 64)
    (key : Bool)
    (same : ∀ i : Nat, i < 192 → n.cells (sp + BitVec.ofNat 64 i) =
      (prepareMac kind m sp sep len).cells (sp + BitVec.ofNat 64 i))
    (out : memoryBytes32 n (sp + 392#64) =
      (hmac32 k (macMessage kind v tail sep)).map UInt8.toBitVec) :
    let c : Mac := ⟨k,macMessage kind v tail sep⟩
    MacState (copyTag n sp key) sp (if key then c.tag else k) (if key then v else c.tag) tail := by
  exact MacState.save (MacState.keep (h.prepare kind sep len) (fun i hi =>
    same i (by have := h.tailSize;omega))) ⟨k,macMessage kind v tail sep⟩ key out

end Crypto.Secp256k1.Sign
