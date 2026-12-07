import Proofs.SHA512Blocks.ARM64OrdinaryTailSaved

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem read64_eq_of_cells savedRegister writeWords_word)
open Crypto.ARM64.Imported (runDecoded write64_cells_outside)
open Crypto.SHA512Block.ARM64 (seedCopyTest_effect updateTailArgsCode)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix tailArguments_effect)

private theorem savedCellOutside (count : Nat) (stack : Word) (i : Fin 12) (j : Fin 8)
    (limit : count ≤ 128) :
    count ≤ (stack - 416#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      (stack - 1056#64 + 824#64)).toNat := by
  have canceled (p a b : Word) : p - 416#64 + a + b - (p - 1056#64 + 824#64) = a + b - 184#64 := by
    have address : p - 1056#64 + 824#64 = p - 232#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [address, deltaAcrossStack, show (232#64 : Word) - 416#64 = -184#64 by decide, ← BitVec.sub_eq_add_neg]
  rw [canceled]
  exact limit.trans ((show ∀ (i : Fin 12) (j : Fin 8),
    128 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 184#64).toNat by decide +kernel) i j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem ordinaryUpdateTailGrants {base : Word} (call : Invocation base) :
    UpdateTailGrants (updateEntry call.view) call.updateTailSite (call.message.bytes.size % 128) := by
  let s := call.view
  let up := updateEntry s
  let tail := call.updateTailSite
  let next := call.tailStart
  let count := call.message.bytes.size % 128
  have stage := ordinaryUpdateStage call
  have site := ordinaryTailSite call
  have copy := ordinaryTailCopy call
  have args := tailArguments_effect tail
  have moved := copyPrefix_effect next count copy.grants count (Nat.le_refl count)
  have stop := seedCopyTest_effect (copyPrefix next count)
  have frame : tail.sp = up.sp - 112#64 := by
    rw [site.stack, stage.stack, BitVec.sub_sub]
    rfl
  have closeStack : (updateReady tail count).sp = up.sp - 112#64 :=
    stop.stack.trans (moved.stack.trans (args.stack.trans frame))
  have rootSpace : up.sp - 112#64 = s.sp - 416#64 := by
    rw [show up.sp = _ from stage.stack, BitVec.sub_sub]
    rfl
  refine ⟨copy.grants, (ordinaryUpdateFront call).grants.bottom, closeStack, ?_, ?_⟩
  · intro i
    have saved : up.sp - 112#64 + BitVec.ofNat 64 (8 * i.val) =
        call.memory.frame.base + BitVec.ofNat 64 (640 + 8 * i.val) := by
      rw [rootSpace, frameAddress s 416 (by decide), BitVec.add_assoc,
        ← show BitVec.ofNat 64 640 = 640#64 from rfl, ← BitVec.ofNat_add]
      rfl
    have closed : (updateReady tail count).mem = (copyPrefix next count).mem := stop.memory
    rw [saved, closed]
    obtain ⟨_, native⟩ := copy.path
    exact moved.read _ 8 (native.keepsReadable _ 8 (call.spanRead _ call.caller.memory.frameValid
      (fun _ hit => .inr (.inr hit)) _ 8 (by change 640 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega)))
  · intro i
    rw [rootSpace]
    let p := s.sp - 416#64 + BitVec.ofNat 64 (8 * i.val)
    have saved : (updateReady tail count).mem.read64 p = tail.mem.read64 p := by
      apply read64_eq_of_cells
      intro j
      have separate : count ≤ (p + BitVec.ofNat 64 j.val - next.readReg64 .x11).toNat := by
        exact (congrArg (fun q : Word => count ≤ (p + BitVec.ofNat 64 j.val - q).toNat) copy.target).mpr
          (savedCellOutside count s.sp i j (Nat.le_of_lt (Nat.mod_lt _ (by decide))))
      have closed : (updateReady tail count).mem = (copyPrefix next count).mem := stop.memory
      exact (congrArg (fun m : Arm64.Memory => m.cells (p + BitVec.ofNat 64 j.val)) closed).trans
        ((moved.outside _ separate).trans (congrArg (fun m : Arm64.Memory => m.cells _) args.memory))
    exact saved.trans (afterBlocksSavedWord call i)

end Crypto.SHA512Blocks.ARM64.Caller
