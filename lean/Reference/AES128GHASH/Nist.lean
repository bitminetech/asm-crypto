import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega

namespace AES128GHASH

abbrev Block := BitVec 128

def reduction : Block := 0xe1000000000000000000000000000000#128

/-- SP 800-38D Algorithm 1, indexed in the input block's most significant bit order. -/
def productState (x h : Block) : Nat → Block × Block
  | 0 => (0, h)
  | i + 1 =>
    let (z, v) := productState x h i
    (if x.getMsbD i then z ^^^ v else z,
      if v.getLsbD 0 then (v >>> 1) ^^^ reduction else v >>> 1)

def mul (x h : Block) : Block := (productState x h 128).1

/-- High limb first, as held in registers by all three scalar implementations. -/
structure Limbs where
  high : BitVec 64
  low : BitVec 64

def Limbs.pack (w : Limbs) : Block := w.high ++ w.low

def shiftInput (x : Limbs) : Limbs :=
  ⟨(x.high <<< 1) ||| (x.low >>> 63), x.low <<< 1⟩

def selectLimbs (x v z : Limbs) : Limbs :=
  let mask := x.high.sshiftRight 63
  ⟨z.high ^^^ (v.high &&& mask), z.low ^^^ (v.low &&& mask)⟩

def shiftKey (v : Limbs) : Limbs :=
  let mask := -(v.low &&& 1#64)
  ⟨(v.high >>> 1) ^^^ (0xe100000000000000#64 &&& mask), (v.low >>> 1) ||| (v.high <<< 63)⟩

theorem shiftInput_pack (x : Limbs) :
    (shiftInput x).pack = x.pack <<< 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [shiftInput, Limbs.pack, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  by_cases low : i < 64
  · simp [low, hi, show i - 1 < 64 by omega]
  · by_cases edge : i = 64
    · subst i
      simp
    · have high : 64 ≤ i - 1 := by omega
      have idx : i - 64 - 1 = i - 1 - 64 := by omega
      have off : i - 64 ≠ 0 := by omega
      have absent : 64 ≤ 63 + (i - 64) := by omega
      have present : i - 64 < 64 := by omega
      simp [low, hi, show i ≠ 0 by omega, show ¬ i - 1 < 64 by omega, idx, off, BitVec.getLsbD_of_ge _ _ absent, present]

private theorem top_mask (x : BitVec 64) : x.sshiftRight 63 =
    if x.getLsbD 63 then BitVec.allOnes 64 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have value : (if 63 + i < 64 then x.getLsbD (63 + i) else x.msb) = x.getLsbD 63 := by
    split
    · congr 1
      omega
    · exact BitVec.msb_eq_getLsbD_last x
  rw [value]
  simp only [show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  cases x.getLsbD 63
  · change false = (0#64).getLsbD i
    rw [BitVec.getLsbD_zero]
  · rw [if_pos rfl, BitVec.getLsbD_allOnes]
    exact (decide_eq_true hi).symm

theorem selectLimbs_pack (x v z : Limbs) :
    (selectLimbs x v z).pack = if x.pack.getLsbD 127 then z.pack ^^^ v.pack else z.pack := by
  simp only [selectLimbs, Limbs.pack, BitVec.getLsbD_append, top_mask,
    show ¬ 127 < 64 by decide, if_false, show 127 - 64 = 63 by decide]
  cases x.high.getLsbD 63
  · change ((z.high ^^^ (v.high &&& 0#64)) ++ (z.low ^^^ (v.low &&& 0#64))) = z.high ++ z.low
    simp only [BitVec.and_zero, BitVec.xor_zero]
  · change ((z.high ^^^ (v.high &&& BitVec.allOnes 64)) ++ (z.low ^^^ (v.low &&& BitVec.allOnes 64))) =
      ((z.high ++ z.low) ^^^ (v.high ++ v.low))
    simp only [BitVec.and_allOnes, BitVec.xor_append]

theorem low_mask (low : BitVec 64) :
    -(low &&& 1#64) = if low.getLsbD 0 then BitVec.allOnes 64 else 0 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases low.getLsbD 0 <;> decide

private theorem right_pack (v : Limbs) :
    (v.high >>> 1) ++ ((v.low >>> 1) ||| (v.high <<< 63)) = v.pack >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Limbs.pack, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_or]
  by_cases low : i < 64
  · by_cases edge : i = 63
    · subst i
      simp
    · have inner : 1 + i < 64 := by omega
      have inner' : i + 1 < 64 := by omega
      simp [low, inner', show i < 63 by omega, Nat.add_comm]
  · have high : ¬ 1 + i < 64 := by omega
    have idx : 1 + (i - 64) = 1 + i - 64 := by omega
    simp [low, high, idx]

set_option maxHeartbeats 400000 in
theorem shiftKey_pack (v : Limbs) :
    (shiftKey v).pack =
      if v.pack.getLsbD 0 then (v.pack >>> 1) ^^^ reduction else v.pack >>> 1 := by
  have bit : v.pack.getLsbD 0 = v.low.getLsbD 0 := by
    rw [Limbs.pack, BitVec.getLsbD_append]
    rfl
  rw [bit]
  unfold shiftKey
  change ((v.high >>> 1) ^^^ (0xe100000000000000#64 &&& -(v.low &&& 1#64))) ++
    ((v.low >>> 1) ||| (v.high <<< 63)) =
    if v.low.getLsbD 0 then (v.pack >>> 1) ^^^ reduction else v.pack >>> 1
  rw [low_mask]
  cases v.low.getLsbD 0
  · change ((v.high >>> 1) ^^^ (0xe100000000000000#64 &&& 0#64)) ++
      ((v.low >>> 1) ||| (v.high <<< 63)) = v.pack >>> 1
    rw [BitVec.and_zero, BitVec.xor_zero]
    exact right_pack v
  · rw [if_pos rfl, if_pos rfl, BitVec.and_allOnes]
    have bits :
        ((v.high >>> 1) ^^^ 0xe100000000000000#64) ++ ((v.low >>> 1) ||| (v.high <<< 63)) =
          (((v.high >>> 1) ++ ((v.low >>> 1) ||| (v.high <<< 63))) ^^^ (0xe100000000000000#64 ++ 0#64)) := by
      simp only [BitVec.xor_append, BitVec.xor_zero]
    exact bits.trans (congrArg (fun shifted => shifted ^^^ reduction) (right_pack v))

/-- ARM64 SBFX selects the low bit and sign-extends it. -/
theorem signed_bit_mask (low : BitVec 64) :
    ((low.extractLsb' 0 1).signExtend 64) = -(low &&& 1#64) := by
  have extract : low.extractLsb' 0 1 = BitVec.ofBool (low.getLsbD 0) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_ofBool, show decide (0 < 1) = true by decide, decide_true,
      Bool.true_and]
  rw [extract, low_mask]
  cases low.getLsbD 0 <;> decide

structure LimbsState where
  input : Limbs
  sum : Limbs
  factor : Limbs

def step (s : LimbsState) : LimbsState :=
  ⟨shiftInput s.input, selectLimbs s.input s.factor s.sum, shiftKey s.factor⟩

def run (x h : Limbs) : Nat → LimbsState
  | 0 => ⟨x, ⟨0, 0⟩, h⟩
  | i + 1 => step (run x h i)

theorem shifted_bit (x : Block) (i : Nat) (inside : i < 128) :
    (x <<< i).getLsbD 127 = x.getMsbD i := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getMsbD_eq_getLsbD]
  simp [inside, show i ≤ 127 by omega]

theorem run_equiv (x h : Limbs) (i : Nat) (bound : i ≤ 128) :
    let out := run x h i
    out.input.pack = x.pack <<< i ∧
      out.sum.pack = (productState x.pack h.pack i).1 ∧
      out.factor.pack = (productState x.pack h.pack i).2 := by
  induction i with
  | zero => exact ⟨by simp [run], by simp [run, productState, Limbs.pack], rfl⟩
  | succ i ih =>
    obtain ⟨input, sum, factor⟩ := ih (by omega)
    dsimp only [run, step, productState]
    rw [shiftInput_pack, selectLimbs_pack, shiftKey_pack, input, sum, factor,
      shifted_bit _ _ (by omega), BitVec.shiftLeft_add]
    exact ⟨rfl, rfl, rfl⟩

theorem full_product (x h : Limbs) : (run x h 128).sum.pack = mul x.pack h.pack :=
  (run_equiv x h 128 (by decide)).2.1

/-- The final nonempty block is padded independently of the incoming stack. -/
def paddedBlock (data : ByteArray) (off : Nat) : Block :=
  (List.range 16).foldl (fun block i => (block <<< 8) ||| (data[off + i]?.getD 0).toBitVec.zeroExtend 128) 0

/-- Incremental Algorithm 2, extended to a nonzero incoming state and partial bytes. -/
def update (y h : Block) (data : ByteArray) : Block :=
  (List.range ((data.size + 15) / 16)).foldl (fun sum i => mul (sum ^^^ paddedBlock data (16 * i)) h) y

theorem update_empty (y h : Block) : update y h ByteArray.empty = y := rfl

#print axioms full_product

end AES128GHASH
