import Proofs.SHA512OneShot.ARM64CallerBlockSite
import Proofs.SHA512OneShot.RISCV64MessageInput

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.ARM64 (updateFrontDone wrapperUpdateEntry hashAddress)
open Crypto.ARM64.Imported (runDecoded)

def Invocation.blockFront {base : Word} (call : Invocation base) :=
  updateFrontDone (wrapperUpdateEntry call.view)

def Invocation.firstBlock {base : Word} (call : Invocation base) :=
  prepared (updateBlockEntry call.blockFront)

structure CompressorSite (base : Word) (s t : Arm64.State) (m : ByteList) : Prop where
  pc : t.pc = base + 632#64
  stack : t.sp = s.sp - 1040#64
  hash : hashAddress t = s.sp - 304#64
  source : t.readReg64 .x1 = s.readReg64 .x0 + BitVec.ofNat 64 m.offset
  count : t.readReg64 .x2 = BitVec.ofNat 64 (messageBlocks m.bytes.data).length
  memory : t.mem = (updateFrontDone (wrapperUpdateEntry s)).mem
  live : t.status = .Running

theorem callerBlockCount {base : Word} (call : Invocation base) :
    call.blockFront.readReg64 .x21 >>> 7 = BitVec.ofNat 64 (messageBlocks call.message.bytes.data).length := by
  rw [show call.blockFront.readReg64 .x21 = _ from (callerBlockSite call).length]
  exact Crypto.SHA512OneShot.RISCV64.fullBlocks call.message call.caller.memory.countFits

set_option maxRecDepth 8192 in
theorem callerCompressorSite {base : Word} (call : Invocation base)
    (present : messageBlocks call.message.bytes.data ≠ []) :
    CompressorSite base call.view call.firstBlock call.message := by
  let front := call.blockFront
  let gate := updateGate front
  let inner := updateBlockEntry front
  have initial := callerBlockSite call
  have entered := updateBlockGate_effect front
  have passed := fullCall_effect gate
  have allocated := blockGate_effect inner
  have fit := call.caller.memory.countFits
  have countFit : (messageBlocks call.message.bytes.data).length < 2^64 := by
    rw [Crypto.Reference.SHA512Digest.messageBlocks_length]
    change call.message.bytes.size / 128 < 2^64
    omega
  have word : BitVec.ofNat 64 (messageBlocks call.message.bytes.data).length ≠ 0#64 := by
    intro h
    have z := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFit] at z
    exact present (List.length_eq_zero_iff.mp z)
  have count : inner.readReg64 .x2 = _ := passed.count.trans (entered.count.trans (callerBlockCount call))
  have positive : front.readReg64 .x21 >>> 7 ≠ 0#64 := fun h => word ((callerBlockCount call).symm.trans h)
  have cursor : inner.pc = base + 624#64 := by
    rw [show inner.pc = _ from passed.target, show gate.pc = _ from entered.cursor,
      if_neg positive, show front.pc = _ from initial.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have same (r : BitVec 5) : call.firstBlock.readReg64 (.gpr r) = inner.readReg64 (.gpr r) := by
    unfold Arm64.State.readReg64
    rw [show call.firstBlock.regs = inner.regs from allocated.registers]
  refine ⟨?_, ?_, (same _).trans (passed.hash.trans (entered.context.trans initial.context)),
    (same _).trans (passed.source.trans (entered.source.trans initial.source)), (same _).trans count,
    allocated.memory.trans (passed.memory.trans entered.memory),
    allocated.status.trans (passed.status.trans (entered.status.trans initial.live))⟩
  · rw [show call.firstBlock.pc = _ from allocated.cursor, cursor, count, if_neg word, BitVec.add_assoc]
    rfl
  · rw [show call.firstBlock.sp = _ from allocated.stack, show inner.sp = _ from passed.stack,
      show gate.sp = _ from entered.stack, show front.sp = _ from initial.stack, BitVec.sub_sub]
    rfl

end Crypto.SHA512OneShot.ARM64
