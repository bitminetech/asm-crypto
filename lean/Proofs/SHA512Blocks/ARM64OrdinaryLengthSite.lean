import Proofs.SHA512Blocks.ARM64OrdinaryFinalExtra

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.SHA512Block.ARM64 (hashAddress)
open Crypto.SHA512OneShot.ARM64 (LengthGrants padBlock padBlock_result padBranch_effect
  clearIndex clearPrefix_effect)

theorem indexEffects (v : Arm64.State) :
    (runDecoded clearIndex v).mem = v.mem ∧ (runDecoded clearIndex v).readReg64 .x10 = 0#64 ∧
      (runDecoded clearIndex v).readReg64 .x21 = v.readReg64 .x21 := ⟨rfl, rfl, rfl⟩

theorem clearReady (v : Arm64.State)
    (write : ∀ i : Fin 14, v.mem.canWrite (v.readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∀ i : Fin 14, (runDecoded clearIndex v).mem.canWrite
      ((runDecoded clearIndex v).readReg64 .x21 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  rw [(indexEffects v).1, (indexEffects v).2.2]
  exact write i

def Invocation.lengthSite {base : Word} (call : Invocation base) := beforeLength call.finalEntryState call.lengthWord

structure OrdinaryLengthSite (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.lengthSite
  stack : call.lengthSite.sp = call.view.sp - 400#64
  context : call.lengthSite.readReg64 .x19 = call.view.sp - 304#64
  output : call.lengthSite.readReg64 .x20 = call.view.readReg64 .x1
  buffer : call.lengthSite.readReg64 .x21 = call.view.sp - 304#64 + 72#64
  encode : LengthGrants call.lengthSite call.lengthWord

private theorem countOutsideBuffer (p : Word) (j : Fin 8) :
    128 ≤ (p + 64#64 + BitVec.ofNat 64 j.val - (p + 72#64)).toNat := by
  have cancel (p k : Word) : p + 64#64 + k - (p + 72#64) = k - 8#64 := by bv_omega
  rw [cancel]
  exact (show ∀ k : Fin 8, 128 ≤ (BitVec.ofNat 64 k.val - 8#64).toNat by decide +kernel) j

private theorem selectedCount {base : Word} (call : Invocation base) :
    call.finalSelected.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord := by
  let initial := call.finalStart
  let p := call.view.sp - 304#64 + 64#64
  let padded := padBlock initial (call.lengthWord.toNat % 128)
  have atPad := ordinaryPaddingSite call
  have padding := padBlock_result initial call.lengthWord atPad.grants
  have branch := padBranch_effect padded call.lengthWord padding.storedCount
  have unchanged : padded.mem.read64 p = initial.mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    apply padding.outside
    rw [show initial.readReg64 .x21 = _ from atPad.buffer]
    exact countOutsideBuffer (call.view.sp - 304#64) j
  exact (congrArg (fun m : Arm64.Memory => m.read64 p) branch.memory).trans
    (unchanged.trans ((congrArg (fun address : Word => initial.mem.read64 (address + 64#64)) atPad.context.symm).trans
      atPad.grants.marker.stored))

private theorem keepExtraPointer (s : Arm64.State) (r : BitVec 5) (which : r = 19#5 ∨ r = 20#5 ∨ r = 21#5) :
    (extraEntry s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rcases which with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [extraEntry, extraCall, extraArgs, extraBranch, staticCount,
      Crypto.SHA512Block.ARM64.seedCallCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem lengthSiteAfterExtra {base : Word} (call : Invocation base) (long : 112 ≤ call.lengthWord.toNat % 128) :
    LinkedPath call.view call.lengthSite ∧ call.lengthSite.sp = call.view.sp - 400#64 ∧
      call.lengthSite.readReg64 .x19 = call.view.sp - 304#64 ∧ call.lengthSite.readReg64 .x20 = call.view.readReg64 .x1 ∧
      call.lengthSite.readReg64 .x21 = call.view.sp - 304#64 + 72#64 ∧
      call.lengthSite.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord := by
  let s := call.view
  let p := s.sp - 304#64 + 64#64
  let old := call.afterExtra
  let indexed := runDecoded clearIndex old
  have selection := ordinaryFinalSelection call
  have extra := ordinaryFinalExtra call long
  have compression := extra.compression.result
  have ctx : old.readReg64 .x19 = s.sp - 304#64 :=
    (compression.registers.regs 19 (by decide)).trans ((keepExtraPointer _ _ (by decide)).trans selection.context)
  have output : old.readReg64 .x20 = s.readReg64 .x1 :=
    (compression.registers.regs 20 (by decide)).trans ((keepExtraPointer _ _ (by decide)).trans selection.output)
  have buffer : old.readReg64 .x21 = s.sp - 304#64 + 72#64 :=
    (compression.registers.regs 21 (by decide)).trans ((keepExtraPointer _ _ (by decide)).trans selection.buffer)
  have stack : old.sp = s.sp - 400#64 := compression.stack.trans extra.inputs.stack
  have atJump := selection.pc.trans (congrArg ((base + 464#64) + ·) (if_neg (by omega :
    ¬call.lengthWord.toNat % 128 < 112)))
  have callMemory : call.extraEntryState.mem = call.finalSelected.mem := (extraEntry_effect call.finalSelected atJump).memory
  have countMemory : old.mem.read64 p = call.extraEntryState.mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    apply compression.outside
    · change 640 ≤ (p + BitVec.ofNat 64 j.val - (call.extraEntryState.sp - 640#64)).toNat
      rw [extra.inputs.stack]
      have pos (sp k : Word) : sp - 304#64 + 64#64 + k - (sp - 400#64 - 640#64) = 800#64 + k := by
        rw [BitVec.sub_sub, deltaAcrossStack]
        have total : (400#64 + 640#64 - 304#64 : Word) = 736#64 := rfl
        rw [total, BitVec.add_assoc, BitVec.add_comm k, ← BitVec.add_assoc]
        rfl
      change 640 ≤ (s.sp - 304#64 + 64#64 + BitVec.ofNat 64 j.val - (s.sp - 400#64 - 640#64)).toNat
      rw [pos]
      exact (show ∀ k : Fin 8, 640 ≤ (800#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
    · change 64 ≤ (p + BitVec.ofNat 64 j.val - hashAddress call.extraEntryState).toNat
      rw [show hashAddress call.extraEntryState = _ from extra.inputs.context]
      have pos (sp k : Word) : sp - 304#64 + 64#64 + k - (sp - 304#64) = 64#64 + k := by
        rw [deltaAcrossStack, BitVec.sub_self, BitVec.add_zero]
      change 64 ≤ (s.sp - 304#64 + 64#64 + BitVec.ofNat 64 j.val - (s.sp - 304#64)).toNat
      rw [pos]
      exact (show ∀ k : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
  have keepIndex (v : Arm64.State) :
      (runDecoded clearIndex v).sp = v.sp ∧ (runDecoded clearIndex v).readReg64 .x19 = v.readReg64 .x19 ∧
        (runDecoded clearIndex v).readReg64 .x20 = v.readReg64 .x20 := ⟨rfl, rfl, rfl⟩
  have indexedBuffer : indexed.readReg64 .x21 = s.sp - 304#64 + 72#64 :=
    (indexEffects old).2.2.trans buffer
  have keep : indexed.mem = old.mem := (indexEffects old).1
  have view := clearPrefix_effect indexed (indexEffects old).2.1 (clearReady old extra.clear) 14 (by decide)
  have closed : call.lengthSite = clearExtraBuffer old := if_neg (by omega)
  have remains : (clearExtraBuffer old).mem.read64 p = old.mem.read64 p := by
    have cleared : (clearExtraBuffer old).mem = _ := view.memory.trans
      (congrArg (fun m => Crypto.HMACSHA256.ARM64.writeWords m (indexed.readReg64 .x21) (fun _ => 0#64) 14) keep)
    apply read64_eq_of_cells
    intro j
    refine (congrArg (fun m : Arm64.Memory => m.cells _) cleared).trans ?_
    apply writeWords_outside
    rw [indexedBuffer]
    exact (by decide : 112 ≤ 128).trans (countOutsideBuffer (s.sp - 304#64) j)
  obtain ⟨clear, _, _⟩ := clearExtra_replays old extra.returnedPC extra.code extra.live extra.clear
  obtain ⟨_, _, body, forms⟩ := clear
  rw [closed]
  exact ⟨extra.returnedPath.trans (LinkedPath.from body (linkLocal forms)), view.stack.trans ((keepIndex old).1.trans stack),
    view.context.trans ((keepIndex old).2.1.trans ctx), view.output.trans ((keepIndex old).2.2.trans output),
    view.buffer.trans indexedBuffer,
    remains.trans (countMemory.trans ((congrArg (fun m : Arm64.Memory => m.read64 p) callMemory).trans (selectedCount call)))⟩

set_option maxRecDepth 8192 in
theorem ordinaryLengthSite {base : Word} (call : Invocation base) : OrdinaryLengthSite base call := by
  let s := call.view
  let t := call.lengthSite
  let stack := call.memory.frame
  have state : LinkedPath s t ∧ t.sp = s.sp - 400#64 ∧ t.readReg64 .x19 = s.sp - 304#64 ∧
      t.readReg64 .x20 = s.readReg64 .x1 ∧ t.readReg64 .x21 = s.sp - 304#64 + 72#64 ∧
      t.mem.read64 (s.sp - 304#64 + 64#64) = call.lengthWord := by
    by_cases short : call.lengthWord.toNat % 128 < 112
    · have same : t = call.finalSelected := if_pos short
      have site := ordinaryFinalSelection call
      rw [same]
      exact ⟨site.path, site.stack, site.context, site.output, site.buffer, selectedCount call⟩
    · exact lengthSiteAfterExtra call (by omega)
  obtain ⟨⟨events, path⟩, sp, context, out, buf, count⟩ := state
  have canWrite (offset : Word) (destination : Nat)
      (shape : s.sp - 304#64 + 72#64 + offset = stack.base + BitVec.ofNat 64 destination)
      (fits : destination + 8 ≤ 1056) : t.mem.canWrite (t.readReg64 .x21 + offset) 8 = true := by
    rw [buf, shape]
    exact path.keepsWritable _ 8 (call.spanWrite stack call.caller.memory.frameValid (fun _ hit => .inr hit)
      destination 8 fits)
  refine ⟨⟨events, path⟩, sp, context, out, buf, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [context]
    exact count
  · rw [context, frameAddress s 304 (by decide), BitVec.add_assoc]
    exact path.keepsReadable _ 8 (call.spanRead stack call.caller.memory.frameValid (fun _ hit => .inr (.inr hit))
      816 8 (by change 816 + 8 ≤ 1056; decide))
  · exact canWrite 112#64 936 (by change s.sp - 304#64 + 72#64 + 112#64 = s.sp - 1056#64 + 936#64; bv_omega) (by decide)
  · exact canWrite 120#64 944 (by change s.sp - 304#64 + 72#64 + 120#64 = s.sp - 1056#64 + 944#64; bv_omega) (by decide)

end Crypto.SHA512Blocks.ARM64.Caller
