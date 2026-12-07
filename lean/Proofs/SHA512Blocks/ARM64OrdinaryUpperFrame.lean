import Proofs.SHA512Blocks.ARM64OrdinaryUpdatedData

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (write64_cells_outside runDecoded)
open Crypto.HMACSHA256.ARM64 (enter_code enteredState frameMem writeWords_outside)
open Crypto.SHA512Block.ARM64 (hashAddress seedCopyTest_effect SeedRoutine seedFrame_enter wrapperUpdateArgs wrapperInitArgs wrapperSaved)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.SHA512OneShot.ARM64 (copyPrefix copyPrefix_effect tailArguments_effect
  updateFront_effect_at updateBlockGate_effect_at)

theorem offsetDistance (root : Word) (high low : Nat) (fit : high < 1056) (ordered : low ≤ high) :
    (root + BitVec.ofNat 64 high - (root + BitVec.ofNat 64 low)).toNat = high - low := by
  rw [← BitVec.sub_sub, BitVec.add_comm root, BitVec.add_sub_cancel, BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : high < 2^64),
      Nat.mod_eq_of_lt (by omega : low < 2^64)]
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : high < 2^64),
      Nat.mod_eq_of_lt (by omega : low < 2^64)]
    exact ordered

set_option maxRecDepth 8192 in
theorem ordinaryUpdatePreservesUpper {base : Word} (call : Invocation base)
    (off : Nat) (above : 952 ≤ off) (fits : off < 1056) :
    call.updatedState.mem.cells (call.memory.frame.base + BitVec.ofNat 64 off) =
      (updateEntry call.view).mem.cells (call.memory.frame.base + BitVec.ofNat 64 off) := by
  let s := call.view
  let root := call.memory.frame.base
  let p := root + BitVec.ofNat 64 off
  let up := updateEntry s
  let t := call.updateGateState
  let tail := call.updateTailSite
  let next := call.tailStart
  let count := call.message.bytes.size % 128
  have upper (low width : Nat) (fit : low + width ≤ 952) : width ≤ (p - (root + BitVec.ofNat 64 low)).toNat := by
    change width ≤ (root + BitVec.ofNat 64 off - (root + BitVec.ofNat 64 low)).toNat
    rw [offsetDistance root off low fits (by omega)]
    omega
  have opening := ordinaryUpdateFront call
  have stage := ordinaryUpdateStage call
  have gate := ordinaryBlockSite call
  have pre := updateFront_effect_at (updatePushed up) call.lengthWord opening.grants.front 88#64
  have post := updateBlockGate_effect_at (updateFront up) 28#64
  have pushed : updatePushed up = enteredState up 112#64 :=
    enter_code up _ opening.grants.aligned opening.grants.bottom opening.grants.save
  have pos : up.sp - 112#64 = root + BitVec.ofNat 64 640 := by
    rw [show up.sp = _ from stage.stack, BitVec.sub_sub, show (304#64 + 112#64 : Word) = 416#64 from rfl]
    exact frameAddress s 416 (by decide)
  have countPos : (updatePushed up).readReg64 .x0 + 64#64 = root + BitVec.ofNat 64 816 := by
    rw [(ordinaryUpdateFront call).context, frameAddress s 304 (by decide), BitVec.add_assoc]
    rfl
  have gateMem : t.mem = (updatePushed up).mem.write64 ((updatePushed up).readReg64 .x0 + 64#64) call.lengthWord :=
    post.memory.trans pre.memory
  have initKeep : t.mem.cells p = up.mem.cells p := by
    refine (congrArg (fun m : Arm64.Memory => m.cells p) gateMem).trans ?_
    have first := write64_cells_outside (updatePushed up).mem ((updatePushed up).readReg64 .x0 + 64#64) p call.lengthWord
      (by rw [countPos]; exact upper 816 8 (by decide))
    refine first.trans ((congrArg (fun v : Arm64.State => v.mem.cells p) pushed).trans ?_)
    change (frameMem up 112#64).cells p = up.mem.cells p
    unfold frameMem
    apply writeWords_outside
    rw [pos]
    exact upper 640 96 (by decide)
  have mayCompress : tail.mem.cells p = t.mem.cells p := by
    by_cases empty : t.readReg64 .x2 = 0#64
    · exact congrArg (fun v : Arm64.State => v.mem.cells p) (show tail = t from if_pos empty)
    · have dispatch := ordinaryDispatchGrants call
      obtain ⟨_, position, gateCount, running⟩ := updatePrelude_replays up opening.grants
        stage.pc stage.text stage.running
      have nonempty : call.lengthWord >>> 7 ≠ 0#64 := fun z => empty (gateCount.trans z)
      have pc := position.trans (congrArg ((base + 160#64) + ·) (if_neg nonempty))
      have entered := direct_effect t pc dispatch.aligned dispatch.write
      have core := dispatch.borrow.admits pc running dispatch.aligned dispatch.write
      have same : tail = returned (fullEntry t) (t.readReg64 .x2).toNat := if_neg empty
      have kept := core.result.outside p
        (by change 640 ≤ (p - ((fullEntry t).sp - 640#64)).toNat
            have stack : (fullEntry t).sp = s.sp - 416#64 := entered.stack.trans gate.stack
            rw [stack, BitVec.sub_sub, show (416#64 + 640#64 : Word) = 1056#64 from rfl,
                show s.sp - 1056#64 = root + BitVec.ofNat 64 0 by change s.sp - 1056#64 = root + 0#64; rw [BitVec.add_zero]; rfl]
            exact upper 0 640 (by decide))
        (by change 64 ≤ (p - hashAddress (fullEntry t)).toNat
            have hash : hashAddress (fullEntry t) = (fullAddresses t).hash := entered.context
            have adr : fullAddresses t = _ := gate.addresses
            rw [hash, adr]
            exact upper 752 64 (by decide))
      have stored := write64_cells_outside t.mem (fullAddresses t).count p (t.readReg64 .x2)
        (by have adr : fullAddresses t = _ := gate.addresses; rw [adr]; exact upper 736 8 (by decide))
      exact (congrArg (fun v : Arm64.State => v.mem.cells p) same).trans
        (kept.trans ((congrArg (fun m : Arm64.Memory => m.cells p) entered.memory).trans stored))
  have rights := ordinaryTailCopy call
  have moved := copyPrefix_effect next count rights.grants count (Nat.le_refl count)
  have stop := seedCopyTest_effect (copyPrefix next count)
  have args := tailArguments_effect tail
  have memory : call.updatedState.mem = (copyPrefix next count).mem :=
    (ordinaryUpdate_replays call).2.memory.trans (show (updateReady tail count).mem = _ from stop.memory)
  have copyKeeps := moved.outside p (by
    rw [rights.target]
    exact (Nat.le_of_lt (Nat.mod_lt _ (by decide))).trans (upper 824 128 (by decide)))
  exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
    (copyKeeps.trans ((congrArg (fun m : Arm64.Memory => m.cells p) args.memory).trans (mayCompress.trans initKeep)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem ordinaryInitPreservesUpper {base : Word} (call : Invocation base)
    (off : Nat) (above : 952 ≤ off) (fits : off < 1056) :
    (updateEntry call.view).mem.cells (call.memory.frame.base + BitVec.ofNat 64 off) =
      (frameMem call.view 96#64).cells (call.memory.frame.base + BitVec.ofNat 64 off) := by
  let s := call.view
  let init := initEntry s
  let p := call.memory.frame.base + BitVec.ofNat 64 off
  have site := initStages call
  have initEffect := Crypto.SHA512.ARM64.arm_effect init site.operands
  have mem (t : Arm64.State) : (runDecoded [updateBranch] (runDecoded wrapperUpdateArgs t)).mem = t.mem := rfl
  have skip (t : Arm64.State) : (runDecoded [initBranch] (runDecoded wrapperInitArgs t)).mem = t.mem := rfl
  have saved : init.mem = frameMem s 96#64 :=
    (skip (wrapperSaved s)).trans (seedFrame_enter .wrapper s site.frame).memory
  have atBuffer : Crypto.SHA512.ARM64.buffer init = call.memory.frame.base + BitVec.ofNat 64 752 := by
    rw [Crypto.SHA512.ARM64.buffer, show init.readReg64 .x0 = init.sp from initContext s,
      show init.sp = _ from initStack s site.frame]
    exact frameAddress s 304 (by decide)
  have apart : 72 ≤ (p - Crypto.SHA512.ARM64.buffer init).toNat := by
    rw [atBuffer, show p = _ from rfl, offsetDistance _ _ _ fits (by omega : 752 ≤ off)]
    omega
  exact (congrArg (fun m : Arm64.Memory => m.cells p) ((mem (initialized s)).trans initEffect.1)).trans
    ((writeWords_outside _ _ _ 9 p apart).trans (congrArg (fun m : Arm64.Memory => m.cells p) saved))

end Crypto.SHA512Blocks.ARM64.Caller
