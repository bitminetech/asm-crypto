import Proofs.SHA512Blocks.ARM64OrdinaryBlockBorrow
import Proofs.SHA512Blocks.ARM64UpdateTailView

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.SHA512Blocks.ARM64 (returned)

def Invocation.updateTailSite {base : Word} (call : Invocation base) := afterBlocks (updateEntry call.view)

structure OrdinaryTailSite (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.updateTailSite
  pc : call.updateTailSite.pc = base + 340#64
  live : call.updateTailSite.status = .Running
  text : (update (base + 160#64)).CodeLoaded call.updateTailSite.mem
  stack : call.updateTailSite.sp = call.view.sp - 416#64
  context : call.updateTailSite.readReg64 .x19 = call.view.sp - 304#64
  data : call.updateTailSite.readReg64 .x20 = (call.memory.payload call.message).base +
    BitVec.ofNat 64 (128 * (call.message.bytes.size / 128))
  length : call.updateTailSite.readReg64 .x21 = BitVec.ofNat 64 call.message.bytes.size

private theorem gateLength {base : Word} (call : Invocation base) :
    call.updateGateState.readReg64 .x21 = BitVec.ofNat 64 call.message.bytes.size := by
  have front := ordinaryUpdateFront call
  have effect := Crypto.SHA512OneShot.ARM64.updateFront_effect_at (updatePushed (updateEntry call.view)) _
    front.grants.front 88#64
  have gate := Crypto.SHA512OneShot.ARM64.updateBlockGate_effect_at (updateFront (updateEntry call.view)) 28#64
  exact gate.length.trans effect.count

private theorem blocksBytes {base : Word} (call : Invocation base) :
    rootBlockCount call <<< 7 = BitVec.ofNat 64 (128 * (call.message.bytes.size / 128)) := by
  apply BitVec.eq_of_toNat_eq
  unfold rootBlockCount
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have fit : call.message.bytes.size / 128 < 2^64 := by have := call.caller.memory.countFits; omega
  rw [Nat.mod_eq_of_lt fit, Nat.mul_comm (call.message.bytes.size / 128)]

set_option maxRecDepth 8192 in
theorem ordinaryTailSite {base : Word} (call : Invocation base) : OrdinaryTailSite base call := by
  let t := call.updateGateState
  let tail := call.updateTailSite
  let s := call.view
  have site := ordinaryBlockSite call
  have begin := ordinaryUpdateStage call
  have opened := ordinaryUpdateFront call
  have rights := ordinaryDispatchGrants call
  obtain ⟨updated, position, live, text⟩ := updateThroughBlocks (updateEntry s) opened.grants (fun _ => rights)
    begin.pc begin.text begin.running
  have pc : tail.pc = base + 340#64 := by
    rw [show tail.pc = _ from position, BitVec.add_assoc]
    rfl
  have context : t.readReg64 .x19 = s.sp - 304#64 :=
    (congrArg Addresses.hash site.addresses).trans (frameAddress s 304 (by decide)).symm
  have data : t.readReg64 .x20 = (call.memory.payload call.message).base := congrArg Addresses.data site.addresses
  have len := gateLength call
  have regs : tail.sp = s.sp - 416#64 ∧ tail.readReg64 .x19 = s.sp - 304#64 ∧
      tail.readReg64 .x20 = (call.memory.payload call.message).base +
        BitVec.ofNat 64 (128 * (call.message.bytes.size / 128)) ∧
      tail.readReg64 .x21 = BitVec.ofNat 64 call.message.bytes.size := by
    by_cases empty : t.readReg64 .x2 = 0#64
    · have same : tail = t := if_pos empty
      have shift : t.readReg64 .x2 <<< 7 = 0#64 := by rw [empty]; rfl
      have offset := (blocksBytes call).symm.trans ((congrArg (fun n : Word => n <<< (7 : Nat)) site.count).symm.trans shift)
      rw [same]
      exact ⟨site.stack, context, data.trans (by rw [offset, BitVec.add_zero]), len⟩
    · have same : tail = returned (fullEntry t) (t.readReg64 .x2).toNat := if_neg empty
      obtain ⟨_, gatePC, count, gateLive⟩ := updatePrelude_replays (updateEntry s) opened.grants begin.pc begin.text begin.running
      have nonempty : BitVec.ofNat 64 call.message.bytes.size >>> 7 ≠ 0#64 := fun zero => empty (count.trans zero)
      have atFull := gatePC.trans (congrArg ((base + 160#64) + ·) (if_neg nonempty))
      have callee := rights.borrow.admits atFull gateLive rights.aligned rights.write
      have direct := direct_effect t atFull rights.aligned rights.write
      have regs := compressionTailRegisters t callee
      have src := regs.source.trans (congrArg (fun n : Word => n + (t.readReg64 .x2 <<< 7)) data)
      have shifted := (congrArg (fun n : Word => n <<< (7 : Nat)) site.count).trans (blocksBytes call)
      rw [same]
      exact ⟨callee.result.stack.trans (direct.stack.trans site.stack), regs.context.trans context,
        src.trans (congrArg ((call.memory.payload call.message).base + ·) shifted), regs.length.trans len⟩
  exact ⟨begin.path.trans updated, pc, live, text, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2⟩

end Crypto.SHA512Blocks.ARM64.Caller
