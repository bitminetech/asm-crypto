import Proofs.SHA512Blocks.ARM64OrdinaryFinalSite
import Proofs.SHA512Blocks.ARM64OrdinaryBlockDigest

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word compress initial)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.ARM64 (hashAddress seedCopyTest_effect)
open Crypto.SHA512Blocks.ARM64 (returned)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.SHA512OneShot.ARM64 (copyPrefix copyPrefix_effect tailArguments_effect)

def Invocation.chain {base : Word} (call : Invocation base) :=
  (messageBlocks call.message.bytes.data).foldl (fun h block => compress block h) initial

private theorem updateGate_countWord {base : Word} (call : Invocation base) :
    call.updateGateState.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord := by
  let up := updateEntry call.view
  let p := call.view.sp - 304#64 + 64#64
  have opened := ordinaryUpdateFront call
  have front := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed up) _ opened.grants.front 88#64
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront up) 28#64
  have memory : call.updateGateState.mem = (updatePushed up).mem.write64 p call.lengthWord := gate.memory.trans
    ((show (updateFront up).mem = _ from front.memory).trans
      (congrArg (fun q : Word => (updatePushed up).mem.write64 (q + 64#64) call.lengthWord) opened.context))
  have value := writeWords_word (updatePushed up).mem p (fun _ => call.lengthWord) 1 0 (by decide) (by decide)
  exact (congrArg (fun m : Arm64.Memory => m.read64 p) memory).trans (by
    simpa only [Crypto.HMACSHA256.ARM64.writeWords, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using value)

private theorem countNotWrittenByBlocks (sp : Word) (j : Fin 8) :
    8 ≤ (sp - 304#64 + 64#64 + BitVec.ofNat 64 j.val - (sp - 320#64)).toNat ∧
    64 ≤ (sp - 304#64 + 64#64 + BitVec.ofNat 64 j.val - (sp - 304#64)).toNat ∧
    640 ≤ (sp - 304#64 + 64#64 + BitVec.ofNat 64 j.val - (sp - 416#64 - 640#64)).toNat := by
  have counter (p x : Word) : p - 304#64 + 64#64 + x - (p - 320#64) = 80#64 + x := by bv_omega
  have context (p x : Word) : p - 304#64 + 64#64 + x - (p - 304#64) = 64#64 + x := by bv_omega
  have frame (p x : Word) : p - 304#64 + 64#64 + x - (p - 416#64 - 640#64) = 816#64 + x := by bv_omega
  rw [counter, context, frame]
  exact (show ∀ i : Fin 8, 8 ≤ (80#64 + BitVec.ofNat 64 i.val).toNat ∧
    64 ≤ (64#64 + BitVec.ofNat 64 i.val).toNat ∧ 640 ≤ (816#64 + BitVec.ofNat 64 i.val).toNat by decide +kernel) j

set_option maxRecDepth 8192 in
private theorem tailSite_countWord {base : Word} (call : Invocation base) :
    call.updateTailSite.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord := by
  let t := call.updateGateState
  let p := call.view.sp - 304#64 + 64#64
  by_cases empty : t.readReg64 .x2 = 0#64
  · have same : call.updateTailSite = t := if_pos empty
    exact (congrArg (fun s : Arm64.State => s.mem.read64 p) same).trans (updateGate_countWord call)
  · have same : call.updateTailSite = returned (fullEntry t) (t.readReg64 .x2).toNat := if_neg empty
    have opened := ordinaryUpdateFront call
    have stage := ordinaryUpdateStage call
    have site := ordinaryBlockSite call
    have grants := ordinaryDispatchGrants call
    obtain ⟨_, pos, count, running⟩ := updatePrelude_replays (updateEntry call.view) opened.grants
      stage.pc stage.text stage.running
    have nonempty : call.lengthWord >>> 7 ≠ 0#64 := fun h => empty (count.trans h)
    have fullPC := pos.trans (congrArg ((base + 160#64) + ·) (if_neg nonempty))
    have entry := direct_effect t fullPC grants.aligned grants.write
    have compression := grants.borrow.admits fullPC running grants.aligned grants.write
    have slot : (fullAddresses t).count = call.view.sp - 320#64 := by
      rw [show fullAddresses t = _ from site.addresses]
      change call.view.sp - 1056#64 + 736#64 = call.view.sp - 320#64
      bv_omega
    have hash : hashAddress (fullEntry t) = call.view.sp - 304#64 := entry.context.trans
      ((congrArg Addresses.hash site.addresses).trans (frameAddress call.view 304 (by decide)).symm)
    have stack : (fullEntry t).sp = call.view.sp - 416#64 := entry.stack.trans site.stack
    have counted : (countStored t).read64 p = t.mem.read64 p := by
      apply read64_eq_of_cells
      intro j
      apply write64_cells_outside
      rw [slot]
      exact (countNotWrittenByBlocks call.view.sp j).1
    have read : (fullEntry t).mem.read64 p = t.mem.read64 p :=
      (congrArg (fun m : Arm64.Memory => m.read64 p) entry.memory).trans counted
    have unchanged : (returned (fullEntry t) (t.readReg64 .x2).toNat).mem.read64 p =
        (fullEntry t).mem.read64 p := by
      apply read64_eq_of_cells
      intro j
      apply compression.result.outside
      · change 640 ≤ (p + BitVec.ofNat 64 j.val - ((fullEntry t).sp - 640#64)).toNat
        rw [stack]
        exact (countNotWrittenByBlocks call.view.sp j).2.2
      · change 64 ≤ (p + BitVec.ofNat 64 j.val - hashAddress (fullEntry t)).toNat
        rw [hash]
        exact (countNotWrittenByBlocks call.view.sp j).2.1
    exact (congrArg (fun s : Arm64.State => s.mem.read64 p) same).trans
      (unchanged.trans (read.trans (updateGate_countWord call)))

private theorem tailSite_chain {base : Word} (call : Invocation base) (i : Fin 8) :
    call.updateTailSite.mem.read64 (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) = call.chain.words.get i := by
  let t := call.updateGateState
  let p := call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)
  have site := ordinaryBlockSite call
  by_cases empty : t.readReg64 .x2 = 0#64
  · have same : call.updateTailSite = t := if_pos empty
    have count := site.count.symm.trans empty
    have zero : call.message.bytes.size / 128 = 0 := (countSize call).symm.trans (congrArg BitVec.toNat count)
    have blocks : messageBlocks call.message.bytes.data = [] := by
      apply List.length_eq_zero_iff.mp
      rw [messageBlocks_length]
      exact zero
    rw [show call.updateTailSite.mem.read64 p = _ from congrArg (fun s : Arm64.State => s.mem.read64 p) same,
      Invocation.chain, blocks]
    exact gateHash call i
  · have same : call.updateTailSite = returned (fullEntry t) (t.readReg64 .x2).toNat := if_neg empty
    exact (congrArg (fun s : Arm64.State => s.mem.read64 p) same).trans
      (ordinaryFullBlocks_reference call (fun z => empty (site.count.trans z)) i)

structure OrdinaryUpdatedData {base : Word} (call : Invocation base) : Prop where
  count : call.updatedState.mem.read64 (call.view.sp - 304#64 + 64#64) = call.lengthWord
  hash : ∀ i : Fin 8, call.updatedState.mem.read64
    (call.view.sp - 304#64 + BitVec.ofNat 64 (8 * i.val)) = call.chain.words.get i
  payload : ∀ i : Fin (call.message.bytes.size % 128), call.updatedState.mem.read8
    (call.view.sp - 304#64 + 72#64 + BitVec.ofNat 64 i.val) =
      call.message.bytes[(128 * (call.message.bytes.size / 128)) + i.val]!.toBitVec

set_option maxRecDepth 8192 in
theorem ordinaryUpdatedData {base : Word} (call : Invocation base) : OrdinaryUpdatedData call := by
  let s := call.view
  let next := call.tailStart
  let tail := call.updateTailSite
  let count := call.message.bytes.size % 128
  let off := 128 * (call.message.bytes.size / 128)
  have copy := ordinaryTailCopy call
  have args := tailArguments_effect tail
  have moved := copyPrefix_effect next count copy.grants count (Nat.le_refl count)
  have stop := seedCopyTest_effect (copyPrefix next count)
  have frame := (ordinaryUpdate_replays call).2
  have copied : call.updatedState.mem = (copyPrefix next count).mem :=
    frame.memory.trans (show (updateReady tail count).mem = _ from stop.memory)
  have target : next.readReg64 .x11 = s.sp - 304#64 + 72#64 := by
    rw [copy.target]
    change s.sp - 1056#64 + 824#64 = _
    bv_omega
  have above (p : Word) (separate : count ≤ (p - next.readReg64 .x11).toNat) :
      call.updatedState.mem.cells p = tail.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) copied).trans
      ((moved.outside p separate).trans (congrArg (fun m : Arm64.Memory => m.cells p) args.memory))
  have keep (w : Nat) (bound : w ≤ 64) : call.updatedState.mem.read64 (s.sp - 304#64 + BitVec.ofNat 64 w) =
      tail.mem.read64 (s.sp - 304#64 + BitVec.ofNat 64 w) := by
    apply read64_eq_of_cells
    intro j
    apply above
    rw [target]
    have diff (p x y : Word) : p - 304#64 + x + y - (p - 304#64 + 72#64) = x + y - 72#64 := by bv_omega
    rw [diff, ← BitVec.ofNat_add]
    have lim : count ≤ 127 := by have := Nat.mod_lt call.message.bytes.size (by decide : 0 < 128); omega
    have small : w + j.val < 72 := by have := j.isLt; omega
    exact lim.trans ((show ∀ i : Fin 72, 127 ≤ (BitVec.ofNat 64 i.val - 72#64).toNat by decide +kernel) ⟨_, small⟩)
  refine ⟨(keep 64 (by decide)).trans (tailSite_countWord call), ?_, ?_⟩
  · intro i
    exact (keep (8 * i.val) (by have := i.isLt; omega)).trans (tailSite_chain call i)
  · intro i
    let p := (call.memory.payload call.message).base + BitVec.ofNat 64 (off + i.val)
    have source : next.readReg64 .x20 + BitVec.ofNat 64 i.val = p := by
      rw [copy.source, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : off + i.val < call.message.bytes.size := by
      have sum : count + off = call.message.bytes.size := Nat.mod_add_div _ _
      have inside := i.isLt
      omega
    have payload := caller_region_contains_offset _ call.caller.memory.payload_valid (off + i.val) fit
    have shared := call.caller.memory.payload_inside payload
    obtain ⟨_, native⟩ := copy.path
    have stayed := native.frame_outside_exclusive call.scoped p (by
      rintro (out | frame)
      · exact call.caller.memory.digestInput p ⟨out, shared⟩
      · exact call.caller.memory.frameInput p ⟨frame, shared⟩)
    have physical : call.updatedState.mem.read8 (next.readReg64 .x11 + BitVec.ofNat 64 i.val) =
        next.mem.read8 p := by
      rw [copied, moved.contents i.val i.isLt, source]
    have bytes := call.encoded.bytes ⟨off + i.val, fit⟩
    have address : p = s.readReg64 .x0 + BitVec.ofNat 64 (call.message.offset + (off + i.val)) := by
      change s.readReg64 .x0 + BitVec.ofNat 64 call.message.offset + BitVec.ofNat 64 (off + i.val) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← target]
    exact physical.trans ((read8_of_cell p stayed).trans ((congrArg (fun q => s.mem.read8 q) address).trans bytes))

end Crypto.SHA512Blocks.ARM64.Caller
