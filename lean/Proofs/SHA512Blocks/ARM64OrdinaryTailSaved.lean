import Proofs.SHA512Blocks.ARM64OrdinaryTailGateSaved

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem read64_eq_of_cells savedRegister writeWords_word)
open Crypto.ARM64.Imported (runDecoded write64_cells_outside)
open Crypto.SHA512Block.ARM64 (seedCopyTest_effect updateTailArgsCode)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512OneShot.ARM64 (copyBuffer_data copyPrefix_effect copyPrefix tailArguments_effect)

set_option maxRecDepth 8192 in
theorem afterBlocksSavedWord {base : Word} (call : Invocation base) (i : Fin 12) :
    call.updateTailSite.mem.read64 (call.view.sp - 416#64 + BitVec.ofNat 64 (8 * i.val)) =
      (updateEntry call.view).readReg64 (savedRegister i.val) := by
  let s := call.view
  let t := call.updateGateState
  let p := s.sp - 416#64 + BitVec.ofNat 64 (8 * i.val)
  have gate := gateSavedWord call i
  by_cases empty : t.readReg64 .x2 = 0#64
  · have same : call.updateTailSite = t := if_pos empty
    exact (congrArg (fun cpu : Arm64.State => cpu.mem.read64 p) same).trans gate
  · have same : call.updateTailSite = returned (fullEntry t) (t.readReg64 .x2).toNat := if_neg empty
    have sited := ordinaryBlockSite call
    have up := ordinaryUpdateStage call
    have opened := ordinaryUpdateFront call
    have grants := ordinaryDispatchGrants call
    obtain ⟨_, pos, count, live⟩ := updatePrelude_replays (updateEntry s) opened.grants up.pc up.text up.running
    have nonempty : BitVec.ofNat 64 call.message.bytes.size >>> 7 ≠ 0#64 := fun zero => empty (count.trans zero)
    have fullPC := pos.trans (congrArg ((base + 160#64) + ·) (if_neg nonempty))
    have admitted := grants.borrow.admits fullPC live grants.aligned grants.write
    have entry := direct_effect t fullPC grants.aligned grants.write
    have slot : (fullAddresses t).count = s.sp - 320#64 := by
      rw [show fullAddresses t = _ from sited.addresses]
      change s.sp - 1056#64 + 736#64 = s.sp - 320#64
      bv_omega
    have hash : hashAddress (fullEntry t) = s.sp - 304#64 :=
      entry.context.trans ((congrArg Addresses.hash sited.addresses).trans (frameAddress s 304 (by decide)).symm)
    have stack : (fullEntry t).sp = s.sp - 416#64 := entry.stack.trans sited.stack
    have stored : (countStored t).read64 p = t.mem.read64 p := by
      apply read64_eq_of_cells
      intro j
      apply write64_cells_outside
      rw [slot]
      exact saveBelowCount s.sp i j
    have outsideBefore : (fullEntry t).mem.read64 p = t.mem.read64 p :=
      (congrArg (fun m : Arm64.Memory => m.read64 p) entry.memory).trans stored
    have outsideAfter : (returned (fullEntry t) (t.readReg64 .x2).toNat).mem.read64 p = (fullEntry t).mem.read64 p := by
      apply read64_eq_of_cells
      intro j
      apply admitted.result.outside
      · change 640 ≤ (p + BitVec.ofNat 64 j.val - ((fullEntry t).sp - 640#64)).toNat
        rw [stack, show p + BitVec.ofNat 64 j.val - (s.sp - 416#64 - 640#64) =
          640#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) by dsimp only [p]; bv_omega]
        exact (show ∀ (i : Fin 12) (j : Fin 8),
          640 ≤ (640#64 + (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)).toNat by decide +kernel) i j
      · change 64 ≤ (p + BitVec.ofNat 64 j.val - hashAddress (fullEntry t)).toNat
        rw [hash]
        exact saveBelowHash s.sp i j
    exact (congrArg (fun cpu : Arm64.State => cpu.mem.read64 p) same).trans
      (outsideAfter.trans (outsideBefore.trans gate))


end Crypto.SHA512Blocks.ARM64.Caller
