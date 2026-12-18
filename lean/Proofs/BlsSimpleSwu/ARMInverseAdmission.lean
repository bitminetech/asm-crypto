import Proofs.BlsSimpleSwu.ARMWrite

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3300000
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.ARM64 renaming layout → invLayout, frame → invFrame

inductive Inversion where
  | invZA | invA | invDen

def Inversion.site : Inversion → CallSite
  | .invZA => .invZA
  | .invA => .invA
  | .invDen => .invDen

def Inversion.lhs : Inversion → Operand
  | .invZA => .work 7
  | .invA => .coeff 0
  | .invDen => .work 3

def Inversion.target : Inversion → Fin 9
  | .invZA => 8
  | .invA => 7
  | .invDen => 7


theorem Inversion.separate (op : Inversion) : Operand.work op.target ≠ op.lhs := by
  cases op <;> decide

variable {base : Address} {s : State} {op : Inversion}

structure InverseReady (base : Address) (origin current : State) (op : Inversion) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (read (layout base origin) current.mem op.lhs)

structure InverseGeometry (base : Address) (origin e : State) (op : Inversion) : Prop where
  src : inputArea (invLayout e) = op.lhs.region (layout base origin)
  dst : outputArea (invLayout e) = (Operand.work op.target).region (layout base origin)
  scratch : invFrame e = childArea origin 1168

theorem inverse_geometry {origin : State} (p : InverseReady base origin s op) :
    InverseGeometry base origin (entered op.site s) op := by
  have call := entered_effect op.site base s p.cursor.pc
  constructor
  · change (⟨(entered op.site s).readReg64 .x0, 96⟩ : Region) = _
    rw [call.first]
    cases op <;> simp [Inversion.site, Inversion.lhs, CallSite.first, p.cursor.stack, p.cursor.table,
      Operand.region, layout, Layout.tableArea, Layout.workArea, HMACSHA256.regionSlice]
  · change (⟨(entered op.site s).readReg64 .x1, 96⟩ : Region) = _
    rw [call.second]
    cases op <;> simp [Inversion.site, Inversion.target, CallSite.second, p.cursor.stack,
      Operand.region, layout, Layout.workArea, HMACSHA256.regionSlice]
  · change Region.mk ((entered op.site s).sp - 1168#64) 1168 = _
    rw [call.stack, p.cursor.stack, ← child_base origin _ (by decide : 1168 ≤ 1456)]
    rfl

theorem inverse_literal {p : Address} (held : BlsFp2Inverse.ARM64.constantsMember (inverseAt base) p) :
    literalMember base p := by
  rcases held with (h | h | h) | h | h
  · exact ⟨.invExponent, h⟩
  · exact ⟨.invOne, h⟩
  · exact ⟨.invModulus, h⟩
  · exact ⟨.invAdd, h⟩
  · exact ⟨.invNeg, h⟩

def inverseInvocation (c : Invocation base) (p : InverseReady base c.cpu s op) :
    BlsFp2Inverse.ARM64.Invocation (inverseAt base) := by
  let e := entered op.site s
  have v := layout_valid c
  have call := entered_effect op.site base s p.cursor.pc
  have geo := inverse_geometry p
  have ctx := (LocalState.call (site := op.site) p.toLocalState).2
  have child (a : Address) (m : (invFrame e).Contains a) : (frame c.cpu).Contains a :=
    local_inside c 288 1168 (by decide) (show (childArea c.cpu 1168).Contains a from geo.scratch ▸ m)
  have dest (a : Address) (m : (outputArea (invLayout e)).Contains a) : (frame c.cpu).Contains a :=
    slot_inside c op.target (geo.dst ▸ m)
  have exclusive (a : Address) (h : (BlsFp2Inverse.ARM64.scope (inverseAt base) e).exclusive a) :
      (frame c.cpu).Contains a := h.elim (dest a) (child a)
  have align : base.toNat % 4 = 0 := by have := c.alignedPC; omega
  refine {
    cpu := e
    pc := by rw [call.pc]; cases op <;> rfl
    live := call.live.trans p.cursor.live
    alignedPC := by
      rw [inverseAt, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, align]
      decide +kernel
    alignedSP := by
      change (e.sp &&& 15#64 == 0#64) = true
      rw [call.stack, p.cursor.stack, working_aligned c]
      rfl
    alignedReturn := by rw [call.link]; exact child_return_aligned c op.site
    alignedInput := by
      change (inputArea (invLayout e)).base.toNat % 8 = 0
      rw [geo.src]; exact operand_aligned c op.lhs
    alignedOutput := by
      change (outputArea (invLayout e)).base.toNat % 8 = 0
      rw [geo.dst]; exact operand_aligned c (.work op.target)
    stackAvailable := ?_
    validInput := geo.src.symm ▸ Operand.valid v op.lhs
    validOutput := geo.dst.symm ▸ Operand.valid v (.work op.target)
    inputOutput := by
      rw [geo.src,geo.dst]
      exact fun a h => Operand.distinct v op.separate a ⟨h.2,h.1⟩
    inputStack := by
      rw [geo.src,geo.scratch]
      exact fun a h => Operand.apart v op.lhs a ⟨child_inside c 1168 (by decide) h.2,h.1⟩
    outputStack := by
      rw [geo.dst,geo.scratch]
      exact fun a h => Operand.apart v (.work op.target) a ⟨child_inside c 1168 (by decide) h.2,h.1⟩
    validCode := fun i => c.validCode (.inverse i)
    loaded := fun i => ctx.loaded (.inverse i)
    exponentValid := c.validLiteral .invExponent
    exponentAligned := c.alignedLiteral .invExponent
    oneValid := c.validLiteral .invOne
    modulusValid := c.validLiteral .invModulus
    addConstantsValid := c.validLiteral .invAdd
    negateConstantsValid := c.validLiteral .invNeg
    noCodeWrite := fun a h ⟨i,m⟩ => c.separated a (.inr (exclusive a h)) (.inr (.inl ⟨.inverse i,m⟩))
    noConstantWrite := fun a h m => c.separated a (.inr (exclusive a h)) (.inr (.inr (inverse_literal m)))
    readInput := by rw [geo.src]; exact operand_read c ctx op.lhs
    readOutput := by rw [geo.dst]; exact operand_read c ctx (.work op.target)
    writeOutput := fun a h => ctx.write a (c.writeFrame a (dest a h))
    readStack := fun a h => ctx.read a (c.readFrame a (child a h))
    writeStack := fun a h => ctx.write a (c.writeFrame a (child a h))
    readConstants := ?_
    canonical := ?_
    exponentValue := (congrArg BlsFpNeg.Words.value (ctx.literal_words c .invExponent (by change 48 ≤ 48; decide))).trans
      c.constants.invExponent
    oneValue := (congrArg BlsFpNeg.Words.value (ctx.literal_words c .invOne (by change 48 ≤ 48; decide))).trans c.constants.invOne
    modulusValue := (ctx.literal_words c .invModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus .invModulus (by simp))
    addConstantsValue := (ctx.literal_words c .invAdd (by change 48 ≤ 48; decide)).trans
      (c.constants.directModulus .invAdd (by simp))
    negateConstantsValue := (ctx.literal_words c .invNeg (by change 48 ≤ 48; decide)).trans
      (c.constants.directModulus .invNeg (by simp))
    inverseValue := (ctx.literal_word c .invModulus 48 (by change 56 ≤ 56; decide)).trans
      (c.constants.mulInverse .invModulus (by simp)) }
  · rw [call.stack, p.cursor.stack, workingStack, BitVec.toNat_sub_of_le (by
      simpa only [BitVec.le_def, show (976#64).toNat = 976 from rfl] using
        Nat.le_trans (by decide : 976 ≤ 2432) c.stackAvailable)]
    have enough := c.stackAvailable
    change 1168 ≤ c.cpu.sp.toNat - 976
    omega
  · intro a h
    obtain ⟨k,m⟩ := inverse_literal (base := base) h
    exact ctx.read a (c.readLiteral k a m)
  · change (BlsFp2Mul.coeffs e.mem (inputArea (invLayout e)).base).canonical
    rw [call.memory, geo.src]
    exact p.canonical

#print axioms inverseInvocation

#print axioms Inversion.separate
#print axioms inverse_geometry
#print axioms inverse_literal

end Crypto.BlsSimpleSwu.ARM64
