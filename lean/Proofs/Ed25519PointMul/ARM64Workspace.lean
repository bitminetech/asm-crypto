import Proofs.Ed25519PointMul.ARM64PointRound

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey.ARM64 (SelectInput scalarAddress scalarSelected)

abbrev doubleBase (base : Word) : Word := base + BitVec.ofNat 64 doubleOffset
abbrev addBase (base : Word) : Word := base + BitVec.ofNat 64 addOffset

def roundStack (s : State) : Region := ⟨s.sp - 736#64, 1120⟩

def doubleCode (base : Word) (p : Word) : Prop :=
  (PointDouble.ARM64.wrapperRegion (doubleBase base)).Contains p ∨
    ∃ op, (PointDouble.ARM64.childRegion (doubleBase base) op).Contains p

def addCode (base : Word) (p : Word) : Prop :=
  (PointAdd.ARM64.wrapperRegion (addBase base)).Contains p ∨
    ∃ op, (PointAdd.ARM64.childRegion (addBase base) op).Contains p

structure RoundWorkspace (base : Word) (s : State) : Prop where
  low : 736 ≤ s.sp.toNat
  high : s.sp.toNat + 384 ≤ 2^64
  aligned : s.spAligned = true
  baseAligned : base.toNat % 8 = 0
  read : ∀ p, (roundStack s).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (roundStack s).Contains p → s.mem.canWrite p 1 = true
  doubleDisjoint : ∀ p, (roundStack s).Contains p → ¬doubleCode base p
  addDisjoint : ∀ p, (roundStack s).Contains p → ¬addCode base p
  coefficientDisjoint : (roundStack s).Disjoint (PointAdd.ARM64.coefficientRegion (addBase base))
  doubleText : (PointDouble.ARM64.program (doubleBase base)).CodeLoaded s.mem
  doubleChild : ∀ op, (PointDouble.ARM64.childImage (doubleBase base) op).CodeLoaded s.mem
  doubleFits : (PointDouble.ARM64.wrapperRegion (doubleBase base)).Valid
  doubleChildFits : ∀ op, (PointDouble.ARM64.childRegion (doubleBase base) op).Valid
  addText : (PointAdd.ARM64.program (addBase base)).CodeLoaded s.mem
  addChild : ∀ op, (PointAdd.ARM64.childImage (addBase base) op).CodeLoaded s.mem
  addFits : (PointAdd.ARM64.wrapperRegion (addBase base)).Valid
  addChildFits : ∀ op, (PointAdd.ARM64.childRegion (addBase base) op).Valid
  coefficientFits : (PointAdd.ARM64.coefficientRegion (addBase base)).Valid
  coefficientLoaded : ∀ i : Fin 32, UInt8.ofBitVec (s.mem.read8
    ((PointAdd.ARM64.coefficientRegion (addBase base)).base + BitVec.ofNat 64 i.val)) =
      PointAdd.ARM64.coefficientBytes[i.val]!
  coefficientRead : ∀ p, (PointAdd.ARM64.coefficientRegion (addBase base)).Contains p →
    s.mem.canRead p 1 = true

private theorem checkedPlus (x : Word) (n : Nat) (bound : x.toNat + n < 2^64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  have small : n < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bound]

private theorem checkedMinus (x : Word) (n : Nat) (bound : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have lim := x.isLt
  have small : n < 2^64 := by omega
  rw [BitVec.toNat_sub_of_le (by change n % 2^64 ≤ x.toNat; rwa [Nat.mod_eq_of_lt small])]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

private theorem stackNat {base : Word} {s : State} (c : RoundWorkspace base s) :
    (roundStack s).base.toNat = s.sp.toNat - 736 :=
  checkedMinus s.sp 736 c.low

theorem spaceFits {base : Word} {s : State} (c : RoundWorkspace base s) :
    (roundStack s).Valid := by
  unfold Region.Valid
  rw [stackNat c]
  have low := c.low
  have high := c.high
  change s.sp.toNat - 736 + 1120 ≤ 2^64
  omega

theorem stackSlice {base : Word} {s : State} (c : RoundWorkspace base s)
    (n : Nat) (small : n ≤ 736) {p : Word} (inside : (⟨s.sp - BitVec.ofNat 64 n, n⟩ : Region).Contains p) :
    (roundStack s).Contains p := by
  have lo := c.low
  unfold Region.Contains at inside ⊢
  rw [stackNat c]
  change (s.sp - BitVec.ofNat 64 n).toNat ≤ p.toNat ∧
    p.toNat < (s.sp - BitVec.ofNat 64 n).toNat + n at inside
  rw [checkedMinus s.sp n (by omega)] at inside
  change s.sp.toNat - 736 ≤ p.toNat ∧ p.toNat < s.sp.toNat - 736 + 1120
  omega

theorem pointSlice {base : Word} {s : State} (c : RoundWorkspace base s)
    (n : Nat) (small : n ≤ 256) {p : Word} (inside : (⟨s.sp + BitVec.ofNat 64 n, 128⟩ : Region).Contains p) :
    (roundStack s).Contains p := by
  have hi := c.high
  unfold Region.Contains at inside ⊢
  rw [stackNat c]
  change (s.sp + BitVec.ofNat 64 n).toNat ≤ p.toNat ∧
    p.toNat < (s.sp + BitVec.ofNat 64 n).toNat + 128 at inside
  rw [checkedPlus s.sp n (by omega)] at inside
  change s.sp.toNat - 736 ≤ p.toNat ∧ p.toNat < s.sp.toNat - 736 + 1120
  omega

theorem fitsPoint {base : Word} {s : State} (c : RoundWorkspace base s)
    (n : Nat) (small : n ≤ 256) : (⟨s.sp + BitVec.ofNat 64 n, 128⟩ : Region).Valid := by
  have hi := c.high
  change (s.sp + BitVec.ofNat 64 n).toNat + 128 ≤ 2^64
  rw [checkedPlus s.sp n (by omega)]
  omega

private theorem shiftAligned (p d : Word) (a : p.toNat % 8 = 0) (b : d.toNat % 8 = 0) :
    (p + d).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, a, b]

private theorem linkAligned (base d : Word) (a : base.toNat % 8 = 0) (b : d.toNat % 4 = 0) :
    (base + d).toNat % 4 = 0 := by
  have f : base.toNat % 4 = 0 := by omega
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, f, b]

private theorem alignedSp {s : State} (aligned : s.spAligned = true) : s.sp.toNat % 8 = 0 := by
  have bits := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  rw [BitVec.toNat_and] at bits
  change s.sp.toNat &&& (2^4 - 1) = 0 at bits
  rw [Nat.and_two_pow_sub_one_eq_mod] at bits
  omega

theorem stackPointSeparate {base : Word} {s : State} (c : RoundWorkspace base s)
    (off n : Nat) (small : off ≤ 256) (low : n ≤ 736) :
    (⟨s.sp - BitVec.ofNat 64 n, n⟩ : Region).Disjoint ⟨s.sp + BitVec.ofNat 64 off, 128⟩ := by
  intro p ⟨withinStack, withinPoint⟩
  have lo := c.low
  have hi := c.high
  have spLow := withinStack.2
  have ptLow := withinPoint.1
  change p.toNat < (s.sp - BitVec.ofNat 64 n).toNat + n at spLow
  change (s.sp + BitVec.ofNat 64 off).toNat ≤ p.toNat at ptLow
  rw [checkedMinus s.sp n (by omega)] at spLow
  rw [checkedPlus s.sp off (by omega)] at ptLow
  omega

theorem pointSeparate {base : Word} {s : State} (c : RoundWorkspace base s)
    (left right : Nat) (ordered : left + 128 ≤ right) (small : right ≤ 256) :
    (⟨s.sp + BitVec.ofNat 64 left, 128⟩ : Region).Disjoint ⟨s.sp + BitVec.ofNat 64 right, 128⟩ := by
  intro p ⟨withinLeft, withinRight⟩
  have hi := c.high
  have leftHigh := withinLeft.2
  have rightLow := withinRight.1
  change p.toNat < (s.sp + BitVec.ofNat 64 left).toNat + 128 at leftHigh
  change (s.sp + BitVec.ofNat 64 right).toNat ≤ p.toNat at rightLow
  rw [checkedPlus s.sp left (by omega)] at leftHigh
  rw [checkedPlus s.sp right (by omega)] at rightLow
  omega

theorem admitsDouble {base : Word} {s : State} (c : RoundWorkspace base s)
    (pc : s.pc = base + 208#64) (live : s.status = .Running)
    (valid : WellFormed (pointAt s s.sp)) :
    ∃ inv : DoubleCall base, inv.cpu = doubleEntered s := by
  let t := doubleEntered s
  have args := doubleArguments s
  have ireg : PointDouble.ARM64.inputRegion t = ⟨s.sp + 0#64, 128⟩ := by
    unfold PointDouble.ARM64.inputRegion
    rw [args.x0]
    rfl
  have oreg : PointDouble.ARM64.outputRegion t = ⟨s.sp + 128#64, 128⟩ := by
    unfold PointDouble.ARM64.outputRegion
    rw [args.x1]
    rfl
  have stk : PointDouble.ARM64.stackRegion t = ⟨s.sp - 544#64, 544⟩ := by
    unfold PointDouble.ARM64.stackRegion
    rw [args.stack]
  have aSp := alignedSp c.aligned
  refine ⟨{ cpu := t
            entry := ?_
            live := args.status.trans live
            text := args.memory.symm ▸ c.doubleText
            child := fun op => args.memory.symm ▸ c.doubleChild op
            wrapperFits := c.doubleFits
            codeAligned := shiftAligned _ _ c.baseAligned (by decide)
            childFits := c.doubleChildFits
            inputFits := ireg.symm ▸ fitsPoint c 0 (by decide)
            outputFits := oreg.symm ▸ fitsPoint c 128 (by decide)
            stackFits := ?_
            inputAligned := ?_
            outputAligned := ?_
            stackAligned := ?_
            returnAligned := ?_
            inputValid := ?_
            inputRead := ?_
            stackRead := ?_
            stackWrite := ?_
            outputWrite := ?_
            stackShared := ?_
            outputShared := ?_
            stackOutput := ?_ }, rfl⟩
  · rw [show t.pc = s.pc + 800#64 from args.pc, pc, BitVec.add_assoc]
    rfl
  · rw [args.stack]; have := c.low; omega
  · rw [ireg]; exact shiftAligned _ _ aSp (by decide)
  · rw [oreg]; exact shiftAligned _ _ aSp (by decide)
  · change (t.sp &&& 15#64 == 0#64) = true
    exact args.stack.symm ▸ c.aligned
  · rw [args.link, pc, BitVec.add_assoc]
    exact linkAligned _ _ c.baseAligned (by decide)
  · rw [ireg]
    change WellFormed (pointAt t (s.sp + 0#64))
    unfold pointAt
    rw [args.memory, BitVec.add_zero]
    exact valid
  · rw [ireg, args.memory]
    exact fun p h => c.read p (pointSlice c 0 (by decide) h)
  · rw [stk, args.memory]
    exact fun p h => c.read p (stackSlice c 544 (by decide) h)
  · rw [stk, args.memory]
    exact fun p h => c.write p (stackSlice c 544 (by decide) h)
  · rw [oreg, args.memory]
    exact fun p h => c.write p (pointSlice c 128 (by decide) h)
  · rw [stk]
    intro p h shared
    unfold PointDouble.ARM64.shared at shared
    rw [ireg] at shared
    rcases shared with code | code | input
    · exact c.doubleDisjoint p (stackSlice c 544 (by decide) h) (.inl code)
    · exact c.doubleDisjoint p (stackSlice c 544 (by decide) h) (.inr code)
    · exact stackPointSeparate c 0 544 (by decide) (by decide) p ⟨h, input⟩
  · rw [oreg]
    intro p h shared
    unfold PointDouble.ARM64.shared at shared
    rw [ireg] at shared
    rcases shared with code | code | input
    · exact c.doubleDisjoint p (pointSlice c 128 (by decide) h) (.inl code)
    · exact c.doubleDisjoint p (pointSlice c 128 (by decide) h) (.inr code)
    · exact pointSeparate c 0 128 (by decide) (by decide) p ⟨input, h⟩
  · rw [stk, oreg]
    exact stackPointSeparate c 128 544 (by decide) (by decide)


theorem admitsAdd {base : Word} {s : State} (c : RoundWorkspace base s)
    (pc : s.pc = base + 220#64) (live : s.status = .Running)
    (valid : WellFormed (pointAt s (s.sp + 128#64)))
    (rightValid : WellFormed (pointAt s (s.sp + 256#64))) :
    ∃ inv : AddCall base, inv.cpu = addEntered s := by
  let t := addEntered s
  have args := addArguments s
  have ireg : PointAdd.ARM64.inputRegion t = ⟨s.sp + 128#64, 128⟩ := by
    unfold PointAdd.ARM64.inputRegion
    rw [args.x0]
    rfl
  have rreg : PointAdd.ARM64.rightRegion t = ⟨s.sp + 256#64, 128⟩ := by
    unfold PointAdd.ARM64.rightRegion
    rw [args.x1]
    rfl
  have oreg : PointAdd.ARM64.outputRegion t = ⟨s.sp + 0#64, 128⟩ := by
    unfold PointAdd.ARM64.outputRegion
    rw [args.x2 rfl, BitVec.add_zero]
  have stk : PointAdd.ARM64.stackRegion t = ⟨s.sp - 736#64, 736⟩ := by
    unfold PointAdd.ARM64.stackRegion
    rw [args.stack]
  have aSp := alignedSp c.aligned
  refine ⟨{ cpu := t
            entry := ?_
            live := args.status.trans live
            text := args.memory.symm ▸ c.addText
            child := fun op => args.memory.symm ▸ c.addChild op
            wrapperFits := c.addFits
            codeAligned := shiftAligned _ _ c.baseAligned (by decide)
            childFits := c.addChildFits
            inputFits := ireg.symm ▸ fitsPoint c 128 (by decide)
            rightFits := rreg.symm ▸ fitsPoint c 256 (by decide)
            coefficientFits := c.coefficientFits
            outputFits := oreg.symm ▸ fitsPoint c 0 (by decide)
            stackFits := ?_
            inputAligned := ?_
            rightAligned := ?_
            outputAligned := ?_
            stackAligned := ?_
            returnAligned := ?_
            inputValid := ?_
            rightValid := ?_
            coefficientLoaded := ?_
            coefficientRead := args.memory.symm ▸ c.coefficientRead
            rightRead := ?_
            inputRead := ?_
            stackRead := ?_
            stackWrite := ?_
            outputWrite := ?_
            stackShared := ?_
            outputShared := ?_
            stackOutput := ?_ }, rfl⟩
  · rw [show t.pc = s.pc + 228#64 from args.pc, pc, BitVec.add_assoc]
    rfl
  · rw [args.stack]; have := c.low; omega
  · rw [ireg]; exact shiftAligned _ _ aSp (by decide)
  · rw [rreg]; exact shiftAligned _ _ aSp (by decide)
  · rw [oreg]; exact shiftAligned _ _ aSp (by decide)
  · change (t.sp &&& 15#64 == 0#64) = true
    exact args.stack.symm ▸ c.aligned
  · rw [args.link, pc, BitVec.add_assoc]
    exact linkAligned _ _ c.baseAligned (by decide)
  · rw [ireg]
    change WellFormed (pointAt t (s.sp + 128#64))
    unfold pointAt
    rw [args.memory]
    exact valid
  · rw [rreg]
    change WellFormed (pointAt t (s.sp + 256#64))
    unfold pointAt
    rw [args.memory]
    exact rightValid
  · rw [args.memory]
    exact c.coefficientLoaded
  · rw [rreg, args.memory]
    exact fun p h => c.read p (pointSlice c 256 (by decide) h)
  · rw [ireg, args.memory]
    exact fun p h => c.read p (pointSlice c 128 (by decide) h)
  · rw [stk, args.memory]
    exact fun p h => c.read p (stackSlice c 736 (by decide) h)
  · rw [stk, args.memory]
    exact fun p h => c.write p (stackSlice c 736 (by decide) h)
  · rw [oreg, args.memory]
    exact fun p h => c.write p (pointSlice c 0 (by decide) h)
  · rw [stk]
    intro p h shared
    unfold PointAdd.ARM64.shared at shared
    rw [ireg, rreg] at shared
    have whole := stackSlice c 736 (by decide) h
    rcases shared with code | code | input | right | coeff
    · exact c.addDisjoint p whole (.inl code)
    · exact c.addDisjoint p whole (.inr code)
    · exact stackPointSeparate c 128 736 (by decide) (by decide) p ⟨h, input⟩
    · exact stackPointSeparate c 256 736 (by decide) (by decide) p ⟨h, right⟩
    · exact c.coefficientDisjoint p ⟨whole, coeff⟩
  · rw [oreg]
    intro p h shared
    unfold PointAdd.ARM64.shared at shared
    rw [ireg, rreg] at shared
    have whole := pointSlice c 0 (by decide) h
    rcases shared with code | code | input | right | coeff
    · exact c.addDisjoint p whole (.inl code)
    · exact c.addDisjoint p whole (.inr code)
    · exact pointSeparate c 0 128 (by decide) (by decide) p ⟨h, input⟩
    · exact pointSeparate c 0 256 (by decide) (by decide) p ⟨h, right⟩
    · exact c.coefficientDisjoint p ⟨whole, coeff⟩
  · rw [stk, oreg]
    exact stackPointSeparate c 0 736 (by decide) (by decide)


end Crypto.Ed25519.PointMul.ARM64
