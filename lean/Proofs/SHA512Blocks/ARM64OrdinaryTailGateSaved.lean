import Proofs.SHA512Blocks.ARM64OrdinaryTailCopy

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem read64_eq_of_cells savedRegister writeWords_word)
open Crypto.ARM64.Imported (runDecoded write64_cells_outside)
open Crypto.SHA512Block.ARM64 (seedCopyTest_effect updateTailArgsCode)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix tailArguments_effect)

theorem deltaAcrossStack (p a b x y : Word) :
    p - a + x + y - (p - b) = x + y + (b - a) := by
  calc
    p - a + x + y - (p - b) = (p + -p) + (x + y + (b + -a)) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
      ac_rfl
    _ = _ := by
      rw [← BitVec.sub_eq_add_neg p p, BitVec.sub_self, BitVec.zero_add, BitVec.sub_eq_add_neg]

theorem saveBelowCount (sp : Word) (i : Fin 12) (j : Fin 8) :
    8 ≤ (sp - 416#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (sp - 320#64)).toNat := by
  have canceled (p q r : Word) : p - 416#64 + q + r - (p - 320#64) = q + r - 96#64 := by
    rw [deltaAcrossStack, show ((320#64 : Word) - 416#64) = -(96#64 : Word) by decide, ← BitVec.sub_eq_add_neg]
  rw [canceled]
  exact (show ∀ (i : Fin 12) (j : Fin 8),
    8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 96#64).toNat by decide +kernel) i j

theorem saveBelowHash (sp : Word) (i : Fin 12) (j : Fin 8) :
    64 ≤ (sp - 416#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (sp - 304#64)).toNat := by
  have canceled (p q r : Word) : p - 416#64 + q + r - (p - 304#64) = q + r - 112#64 := by
    rw [deltaAcrossStack, show ((304#64 : Word) - 416#64) = -(112#64 : Word) by decide, ← BitVec.sub_eq_add_neg]
  rw [canceled]
  exact (show ∀ (i : Fin 12) (j : Fin 8),
    64 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 112#64).toNat by decide +kernel) i j

private theorem saveBelowLength (sp : Word) (i : Fin 12) (j : Fin 8) :
    8 ≤ (sp - 112#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (sp + 64#64)).toNat := by
  have canceled (p q r : Word) : p - 112#64 + q + r - (p + 64#64) = q + r - 176#64 := by
    rw [← show p - (-64#64) = p + 64#64 by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]]
    rw [deltaAcrossStack, show ((-64#64 : Word) - 112#64) = -(176#64 : Word) by decide, ← BitVec.sub_eq_add_neg]
  rw [canceled]
  exact (show ∀ (i : Fin 12) (j : Fin 8),
    8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 176#64).toNat by decide +kernel) i j

set_option maxRecDepth 8192 in
private theorem savedWordAtGate (up : Arm64.State) (length : Word) (grants : UpdatePreludeGrants up length)
    (context : (updatePushed up).readReg64 .x0 = up.sp) (i : Fin 12) :
    (updateGate up).mem.read64 (up.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
      up.readReg64 (savedRegister i.val) := by
  let p := up.sp - 112#64 + BitVec.ofNat 64 (8 * i.val)
  have entered : updatePushed up = enteredState up 112#64 :=
    enter_code up _ grants.aligned grants.bottom grants.save
  have front := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed up) length grants.front 88#64
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront up) 28#64
  have before : (updateGate up).mem = (updatePushed up).mem.write64 (up.sp + 64#64) length := gate.memory.trans
    ((show (updateFront up).mem = _ from front.memory).trans
      (congrArg (fun q : Word => (updatePushed up).mem.write64 (q + 64#64) length) context))
  have saved : (updatePushed up).mem = frameMem up 112#64 := congrArg Arm64.State.mem entered
  have slot : (frameMem up 112#64).read64 p = up.readReg64 (savedRegister i.val) :=
    writeWords_word up.mem (up.sp - 112#64) (fun k => up.readReg64 (savedRegister k)) 12 i.val i.isLt (by decide)
  have untouched : ((updatePushed up).mem.write64 (up.sp + 64#64) length).read64 p =
      (updatePushed up).mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    exact write64_cells_outside _ _ _ _ (saveBelowLength up.sp i j)
  exact (congrArg (fun m : Arm64.Memory => m.read64 p) before).trans
    (untouched.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) saved).trans slot))

set_option maxRecDepth 8192 in
theorem gateSavedWord {base : Word} (call : Invocation base) (i : Fin 12) :
    call.updateGateState.mem.read64 (call.view.sp - 416#64 + BitVec.ofNat 64 (8 * i.val)) =
      (updateEntry call.view).readReg64 (savedRegister i.val) := by
  let up := updateEntry call.view
  have front := ordinaryUpdateFront call
  have stage := ordinaryUpdateStage call
  have context : (updatePushed up).readReg64 .x0 = up.sp := front.context.trans stage.stack.symm
  have saved : up.sp - 112#64 = call.view.sp - 416#64 := by
    rw [show up.sp = _ from stage.stack, BitVec.sub_sub]
    rfl
  exact (congrArg (fun p : Word => call.updateGateState.mem.read64 (p + BitVec.ofNat 64 (8 * i.val))) saved.symm).trans
    (savedWordAtGate up _ front.grants context i)

end Crypto.SHA512Blocks.ARM64.Caller
