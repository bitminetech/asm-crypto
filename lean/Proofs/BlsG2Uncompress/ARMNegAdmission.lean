import Proofs.BlsG2Uncompress.ARMPublish

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2NegStandard.ARM64 (AmbientInvocation fieldRegion leftAddr resultAddr)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

variable {base : Address} {origin s : State} {x : Element} {y : Nat × Nat}

def outputY (s : State) := regionSlice (output s) 96 96

theorem output_y_inside (c : Invocation base) {p : Address} (h : (outputY c.cpu).Contains p) :
    (output c.cpu).Contains p :=
  regionSlice_inside _ 96 96 c.outputValid (by change 192 ≤ 288; decide) p h

theorem Published.invoke (h : Published base origin s x y 0x2c0) :
    LinkedExecution (imageAt base) s (invokeEventsAt .negate base (workingStack origin)) (entered .negate s) ∧
      Context base origin (entered .negate s) := by
  have invoke := invoke_segment .negate h.cursor.pc (h.context.loaded .wrapper) h.cursor.live
  have effect := entered_effect .negate base s h.cursor.pc
  rw [invoke_observations .negate base s h.cursor.pc, h.cursor.stack] at invoke
  exact ⟨invoke, h.context.advance invoke
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) effect.memory)⟩

theorem neg_addresses (h : Published base origin s x y 0x2c0) :
    leftAddr (entered .negate s) = (yArea origin).base ∧
    resultAddr (entered .negate s) = (outputY origin).base := by
  have effect := entered_effect .negate base s h.cursor.pc
  constructor
  · rw [leftAddr, effect.first, y_base, ← h.cursor.stack]; rfl
  · rw [resultAddr, effect.second]
    change s.readReg64 .x20 + 96#64 = (output origin).base + 96#64
    rw [h.cursor.outputPointer]

theorem neg_input (h : Published base origin s x y 0x2c0) :
    (readFp2 (entered .negate s).mem (leftAddr (entered .negate s))).bytes = packed y := by
  rw [(neg_addresses h).1, (entered_effect .negate base s h.cursor.pc).memory, h.root]

attribute [local irreducible] entered in
noncomputable def negInvocation (c : Invocation base) (h : Published base c.cpu s x y 0x2c0) :
    AmbientInvocation (negAt base) := by
  let e := entered .negate s
  have ctx := h.invoke.2
  have edge := entered_effect .negate base s h.cursor.pc
  have src := (neg_addresses h).1
  have dst := (neg_addresses h).2
  have inputEq : fieldRegion (leftAddr e) = yArea c.cpu := by rw [show leftAddr e = _ from src]; rfl
  have outEq : fieldRegion (resultAddr e) = outputY c.cpu := by rw [show resultAddr e = _ from dst]; rfl
  have reduced : BlsG2Neg.ValidCoordinate (readFp2 e.mem (leftAddr e)).bytes := by
    rw [show (readFp2 e.mem (leftAddr e)).bytes = _ from neg_input h]
    exact h.canonicalY
  refine {
    cpu := e
    pc := edge.pc
    live := edge.live.trans h.cursor.live
    code := ctx.loaded .negate
    codeExtent := c.validCode .negate
    constantsExtent := c.validLiteral .negModulus
    constantsMatch := (ctx.literal_words c .negModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus .negModulus (by simp))
    leftValid := ?_
    resultExtent := ?_
    leftExtent := ?_
    leftDisjoint := ?_
    codeDisjoint := ?_
    constantsDisjoint := ?_
    alignedResult := ?_
    alignedLeft := ?_
    alignedConstants := c.alignedLiteral .negModulus
    alignedStack := ?_
    alignedReturn := ?_
    readLeft := ?_
    readConstants := fun p a => ctx.read p (c.readLiteral .negModulus p a)
    writeResult := ?_ }
  · change (readFp2 e.mem (leftAddr e)).canonical
    simpa only [BlsG2Neg.ValidCoordinate, BlsFp2Add.Coefficients.bytes, BlsFpNeg.Valid,
      BlsFp2Add.Coefficients.canonical, BlsFpNeg.ofLE_words] using reduced
  · rw [outEq]
    exact regionSlice_valid _ 96 96 c.outputValid (by change 192 ≤ 288; decide)
  · rw [inputEq]
    exact local_valid c 1424 96 (by decide)
  · rw [outEq, inputEq]
    exact fun p ⟨a,b⟩ => c.stackOutput p ⟨local_inside c 1424 96 (by decide) b, output_y_inside c a⟩
  · rw [outEq]
    exact fun p ⟨a,b⟩ => c.separated p (.inl (output_y_inside c a)) (.inr (.inl ⟨.negate,b⟩))
  · rw [outEq]
    exact fun p ⟨a,b⟩ => c.separated p (.inl (output_y_inside c a)) (.inr (.inr ⟨.negModulus,b⟩))
  · rw [show resultAddr e = _ from dst]
    change ((output c.cpu).base + 96#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.alignedOutput]
    rfl
  · rw [show leftAddr e = _ from src, y_base]
    exact stack_address_aligned c _ (by decide)
  · change ((entered .negate s).sp &&& 15#64 == 0#64) = true
    rw [edge.stack, h.cursor.stack, working_aligned c]
    rfl
  · rw [show e.readReg64 .lr = _ from edge.link]
    exact child_return_aligned c .negate
  · rw [inputEq]
    exact fun p a => ctx.read p (c.readFrame p (local_inside c 1424 96 (by decide) a))
  · rw [outEq]
    exact fun p a => ctx.write p (c.writeOutput p (output_y_inside c a))

#print axioms negInvocation

#print axioms output_y_inside
#print axioms Published.invoke
#print axioms neg_addresses
#print axioms neg_input

end Crypto.BlsG2Uncompress.ARM64
