import Proofs.Ed25519PointEncode.ARM64PowerArguments

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite)

local notation "PowerCall" => Crypto.Ed25519.FePow.ARM64.Call
local notation "powerStack" => Crypto.Ed25519.FePow.ARM64.stackArea
local notation "powerInput" => Crypto.Ed25519.FePow.ARM64.inputArea
local notation "powerOutput" => Crypto.Ed25519.FePow.ARM64.outputArea
local notation "powerExponent" => Crypto.Ed25519.FePow.ARM64.exponentArea

def slice (r : Region) (offset count : Nat) : Region :=
  ⟨r.base + BitVec.ofNat 64 offset, count⟩

def saveRegion (s : State) : Region := slice (stackRegion s) 352 96

theorem slice_base {r : Region} (valid : r.Valid) {off count : Nat}
    (fits : off + count ≤ r.bytes) (positive : 0 < count) :
    (slice r off count).base.toNat = r.base.toNat + off := by
  have inside : r.base.toNat + off < 2 ^ 64 := by unfold Region.Valid at valid; omega
  have offFits : off < 2 ^ 64 := by omega
  change (r.base + BitVec.ofNat 64 off).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt inside]

theorem slice_valid {r : Region} (valid : r.Valid) {off count : Nat}
    (fits : off + count ≤ r.bytes) (positive : 0 < count) : (slice r off count).Valid := by
  unfold Region.Valid at *
  rw [slice_base valid fits positive]
  change r.base.toNat + off + count ≤ 2 ^ 64
  omega

theorem slice_inside {r : Region} (valid : r.Valid) {off count : Nat}
    (fits : off + count ≤ r.bytes) (positive : 0 < count) (p : Word)
    (inSlice : (slice r off count).Contains p) : r.Contains p := by
  unfold Region.Contains at *
  rw [slice_base valid fits positive] at inSlice
  change r.base.toNat + off ≤ p.toNat ∧ p.toNat < r.base.toNat + off + count at inSlice
  omega

theorem alignedOffset (p offset : Word) (pAligned : p.toNat % 8 = 0)
    (offsetAligned : offset.toNat % 8 = 0) : (p + offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem stackAlignment (sp : Word) (aligned : sp &&& 15#64 = 0#64) :
    (sp - 192#64) &&& 15#64 = 0#64 := by
  rw [BitVec.sub_eq_add_neg]
  exact addAligned16 sp _ aligned (by decide)

theorem stackSlice {base : Word} (c : Invocation base) :
    powerStack (powerEntry c.cpu) = slice (stackRegion c.cpu) 0 256 := by
  simp only [Crypto.Ed25519.FePow.ARM64.stackArea, Crypto.Ed25519.FePow.ARM64.stackBound,
    (powerEntry_arguments c).stack, slice, stackRegion, BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem inputSlice {base : Word} (c : Invocation base) :
    powerInput (powerEntry c.cpu) = slice (inputRegion c.cpu) 64 32 := by
  simp only [Crypto.Ed25519.FePow.ARM64.inputArea, (powerEntry_arguments c).z, slice, inputRegion]

theorem outputSlice {base : Word} (c : Invocation base) :
    powerOutput (powerEntry c.cpu) = slice (stackRegion c.cpu) 256 32 := by
  simp only [Crypto.Ed25519.FePow.ARM64.outputArea, (powerEntry_arguments c).inverse, slice, stackRegion]
  congr 1
  bv_omega

theorem exponentIdentity {base : Word} (c : Invocation base) :
    powerExponent (powerEntry c.cpu) = exponentRegion base := by
  simp only [Crypto.Ed25519.FePow.ARM64.exponentArea, (powerEntry_arguments c).exponent,
    c.entry, exponentRegion]
  rfl

theorem callRead {base : Word} (c : Invocation base) {p : Word}
    (grant : c.cpu.mem.canRead p 1 = true) : (powerEntry c.cpu).mem.canRead p 1 = true := by
  rw [(powerEntry_arguments c).memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ grant

theorem callWrite {base : Word} (c : Invocation base) {p : Word}
    (grant : c.cpu.mem.canWrite p 1 = true) : (powerEntry c.cpu).mem.canWrite p 1 = true := by
  rw [(powerEntry_arguments c).memory, frameMem, writeWords_canWrite]
  exact grant

private theorem codePreserved {base : Word} (c : Invocation base)
    {program : Program} {r : Region}
    (fits : r.Valid) (start : program.base = r.base) (count : program.code.length = r.bytes)
    (contained : ∀ p, r.Contains p → readFootprint base c.cpu p)
    (loaded : program.CodeLoaded c.cpu.mem) : program.CodeLoaded (powerEntry c.cpu).mem := by
  apply codeLoaded_of_cells loaded
  intro i hi
  apply powerEntry_preserves_outside c
  rw [start]
  intro stack
  exact c.stackShared _ stack (contained _ (caller_region_contains_offset r fits i (count ▸ hi)))

theorem exponentKept {base : Word} (c : Invocation base) :
    Crypto.Ed25519.FePow.ARM64.fieldAt (powerEntry c.cpu) (exponentRegion base).base = inverseExponent := by
  rw [inverseExponent, ← c.literal]
  apply Crypto.Ed25519.FePow.ARM64.field_eq_of_cells
  intro i
  apply powerEntry_preserves_outside c
  intro stack
  exact c.stackShared _ stack (.inr (.inr (.inr (.inr (.inl
    (caller_region_contains_offset _ c.exponentFits _ i.isLt))))))

private theorem powerStackFits {base : Word} (c : Invocation base) :
    256 ≤ (powerEntry c.cpu).sp.toNat := by
  rw [(powerEntry_arguments c).stack, BitVec.toNat_sub_of_le]
  · change 256 ≤ c.cpu.sp.toNat - 192
    have := c.stackFits
    omega
  · change 192 ≤ c.cpu.sp.toNat
    have := c.stackFits
    omega

theorem powerMultiplier (base : Word) :
    Crypto.Ed25519.FePow.ARM64.productArea (powerRegion base).base = multiplyRegion base := by
  simp only [Crypto.Ed25519.FePow.ARM64.productArea, powerRegion, Crypto.Ed25519.FePow.ARM64.wrapperArea,
    multiplyRegion, Crypto.Ed25519.FeMul.ARM64.imageRegion, BitVec.add_assoc]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
def childPower {base : Word} (c : Invocation base) : PowerCall (powerRegion base).base := by
  let s := powerEntry c.cpu
  have args := powerEntry_arguments c
  have stackInside : ∀ p, (powerStack s).Contains p → (stackRegion c.cpu).Contains p := by
    rw [show powerStack s = _ from stackSlice c]
    exact slice_inside c.stackValid (by change _ ≤ 448; decide) (by decide)
  have zInside : ∀ p, (powerInput s).Contains p → (inputRegion c.cpu).Contains p := by
    rw [show powerInput s = _ from inputSlice c]
    exact slice_inside c.inputFits (by change _ ≤ 128; decide) (by decide)
  have outInside : ∀ p, (powerOutput s).Contains p → (stackRegion c.cpu).Contains p := by
    rw [show powerOutput s = _ from outputSlice c]
    exact slice_inside c.stackValid (by change _ ≤ 448; decide) (by decide)
  have aligned : s.spAligned = true := by
    change (s.sp &&& 15#64 == 0) = true
    rw [args.stack, stackAlignment c.cpu.sp (beq_iff_eq.mp c.stackAligned)]
    rfl
  have outAligned : s.sp.toNat % 8 = 0 := by
    have h := beq_iff_eq.mp aligned
    have hm := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at hm
    change s.sp.toNat &&& (2 ^ 4 - 1) = 0 at hm
    rw [Nat.and_two_pow_sub_one_eq_mod] at hm
    change s.sp.toNat % 16 = 0 at hm
    omega
  refine {
    cpu := s
    entry := args.pc.trans (congrArg (· + 944#64) c.entry)
    running := args.live.trans c.live
    wrapper := codePreserved c c.powerFits rfl (by
      change (Crypto.Ed25519.FePow.ARM64.powerProgram 0).code.length = 200
      decide +kernel) (fun _ h => .inr (.inl h)) c.power
    multiplier := by
      rw [powerMultiplier]
      exact codePreserved c c.multiplierFits rfl (by
        change (Crypto.Ed25519.FeMul.ARM64.image 0).code.length = 608
        decide +kernel) (fun _ h => .inr (.inr (.inl h))) c.multiplier
    wrapperValid := c.powerFits
    productValid := by rw [powerMultiplier]; exact c.multiplierFits
    inputValid := by rw [show powerInput s = _ from inputSlice c]; exact slice_valid c.inputFits (by change _ ≤ 128; decide) (by decide)
    exponentValid := by rw [show powerExponent s = _ from exponentIdentity c]; exact c.exponentFits
    outputValid := by rw [show powerOutput s = _ from outputSlice c]; exact slice_valid c.stackValid (by change _ ≤ 448; decide) (by decide)
    inputAligned := by rw [show (powerInput s).base = _ from args.z]; exact alignedOffset _ _ c.inputAligned (by decide)
    exponentAligned := by rw [show (powerExponent s).base = _ from args.exponent, c.entry]; exact alignedOffset _ _ c.codeAligned (by decide)
    outputAligned := by rw [show (powerOutput s).base = _ from args.inverse, ← args.stack]; exact outAligned
    stackAligned := aligned
    stackFits := powerStackFits c
    returnAligned := ?_
    exponentFits := ?_
    stackWrapper := fun p h => c.stackShared p (stackInside p h.1) (.inr (.inl h.2))
    stackMultiplier := by
      rw [powerMultiplier]
      exact fun p h => c.stackShared p (stackInside p h.1) (.inr (.inr (.inl h.2)))
    stackInput := fun p h => c.stackShared p (stackInside p h.1) (.inr (.inr (.inr (.inr (.inr (zInside p h.2))))))
    stackExponent := ?_
    stackOutput := ?_
    outputWrapper := fun p h => c.stackShared p (outInside p h.1) (.inr (.inl h.2))
    outputMultiplier := by
      rw [powerMultiplier]
      exact fun p h => c.stackShared p (outInside p h.1) (.inr (.inr (.inl h.2)))
    outputInput := fun p h => c.stackShared p (outInside p h.1) (.inr (.inr (.inr (.inr (.inr (zInside p h.2))))))
    outputExponent := ?_
    inputRead := fun p h => callRead c (c.inputRead p (zInside p h))
    exponentRead := ?_
    outputWrite := fun p h => callWrite c (c.stackWrite p (outInside p h))
    stackRead := fun p h => callRead c (c.stackRead p (stackInside p h))
    stackWrite := fun p h => callWrite c (c.stackWrite p (stackInside p h))
  }
  · rw [show s.readReg64 .lr = _ from args.link, c.entry, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    change (base.toNat + 56) % 4 = 0
    have := c.codeAligned
    omega
  · rw [show (powerExponent s).base = (exponentRegion base).base from congrArg Region.base (exponentIdentity c),
      exponentKept c, inverseExponent_value]
    decide
  · rw [show powerExponent s = _ from exponentIdentity c]
    exact fun p h => c.stackShared p (stackInside p h.1) (.inr (.inr (.inr (.inr (.inl h.2)))))
  · rw [show powerStack s = _ from stackSlice c, show powerOutput s = _ from outputSlice c]
    intro p h
    obtain ⟨lower, upper⟩ := h
    unfold Region.Contains at lower upper
    rw [slice_base c.stackValid (by change 0 + 256 ≤ 448; decide) (by decide)] at lower
    rw [slice_base c.stackValid (by change 256 + 32 ≤ 448; decide) (by decide)] at upper
    change (stackRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 256 at lower
    change (stackRegion c.cpu).base.toNat + 256 ≤ p.toNat ∧ p.toNat < (stackRegion c.cpu).base.toNat + 256 + 32 at upper
    omega
  · rw [show powerExponent s = _ from exponentIdentity c]
    exact fun p h => c.stackShared p (outInside p h.1) (.inr (.inr (.inr (.inr (.inl h.2)))))
  · rw [show powerExponent s = _ from exponentIdentity c]
    exact fun p h => callRead c (c.literalRead p h)

theorem powerScopeInside {base : Word} (c : Invocation base) :
    let child := Crypto.Ed25519.FePow.ARM64.borrow (powerRegion base).base (powerEntry c.cpu)
    let outer := borrow base c.cpu
    (∀ p, child.protected p → outer.protected p) ∧
      (∀ p, child.exclusive p → outer.exclusive p) := by
  let child := Crypto.Ed25519.FePow.ARM64.borrow (powerRegion base).base (powerEntry c.cpu)
  let outer := borrow base c.cpu
  have exclusive : ∀ p, child.exclusive p → outer.exclusive p := by
    intro p h
    apply Or.inl
    change (powerStack (powerEntry c.cpu)).Contains p ∨ (powerOutput (powerEntry c.cpu)).Contains p at h
    rw [stackSlice c, outputSlice c] at h
    exact h.elim (slice_inside c.stackValid (by change 0 + 256 ≤ 448; decide) (by decide) p)
      (slice_inside c.stackValid (by change 256 + 32 ≤ 448; decide) (by decide) p)
  refine ⟨fun p h => ?_, exclusive⟩
  rcases h with shared | ex
  · apply Or.inl
    change (powerRegion base).Contains p ∨
      (Crypto.Ed25519.FePow.ARM64.productArea (powerRegion base).base).Contains p ∨
      (powerInput (powerEntry c.cpu)).Contains p ∨ (powerExponent (powerEntry c.cpu)).Contains p at shared
    rw [powerMultiplier, inputSlice c, exponentIdentity c] at shared
    rcases shared with power | mul | input | exponent
    · exact .inr (.inl power)
    · exact .inr (.inr (.inl mul))
    · exact .inr (.inr (.inr (.inr (.inr
        (slice_inside c.inputFits (by change 64 + 32 ≤ 128; decide) (by decide) p input)))))
    · exact .inr (.inr (.inr (.inr (.inl exponent))))
  · exact .inr (exclusive p ex)

end Crypto.Ed25519.PointEncode.ARM64
