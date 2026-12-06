import Proofs.SHA512OneShot.RISCV64CallerDescriptorSail
import Proofs.SHA512OneShot.RISCV64UpdateBlocksSail
import Proofs.Ed25519PublicKey.RISCV64SHAUpdateControlAdmission

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (dataEvents)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.Keccak256 (byteLength)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.update

abbrev Invocation.updateEntered {base : Addr} (call : Invocation base) :=
  seedUpdateEntered (seedWrapperUpdateEntry call.view)

abbrev Invocation.updateBlockSite {base : Addr} (call : Invocation base) :=
  seedUpdateBeforeBlocks call.updateEntered

def callerBlockGate {base : Addr} (call : Invocation base) :
    SegmentAccess seedUpdateCheckBlocksImage seedUpdateCheckBlocks call.updateBlockSite (fullGate call.updateBlockSite) := by
  let s := call.updateEntered
  let atGate := call.updateBlockSite
  have memory := descriptorMemory_fromCaller call
  have text := memory.text.segment (descriptorSail_fromCaller call) (by decide +kernel) rfl
  have input := updateFromCaller call
  have init := emptyUpdate_effect s _ input.abi.empty input.descriptor.count
  have pc : atGate.pc = (base + 176#64) + 126#64 := by
    rw [show atGate.pc = _ from init.cursor, memory.pc, BitVec.add_assoc]
    rfl
  have even : atGate.pc.toNat % 2 = 0 := by
    rw [show atGate.pc = _ from init.cursor]
    exact forwardEven s.pc 98 memory.even (by decide)
  have split : image.take 44 ++ seedUpdateCheckBlocksImage ++ image.drop 46 = image := by decide +kernel
  exact segmentFromLoadedText (base + 176#64) (image.take 44) seedUpdateCheckBlocksImage (image.drop 46)
    seedUpdateCheckBlocks pc even (by rw [split]; exact text.loaded) 208 text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

set_option maxRecDepth 8192 in
theorem callerBlockCount {base : Addr} (call : Invocation base) :
    call.updateBlockSite.reg 18#5 >>> 7 = BitVec.ofNat 64 (messageBlocks call.message.bytes.data).length := by
  have input := updateFromCaller call
  have data := emptyUpdate_effect call.updateEntered _ input.abi.empty input.descriptor.count
  rw [show call.updateBlockSite.reg 18#5 = _ from data.bytes]
  exact call.blockCount

set_option maxRecDepth 8192 in
def callerBlockCall {base : Addr} (call : Invocation base)
    (nonempty : (messageBlocks call.message.bytes.data).length ≠ 0) :
    SegmentAccess updateFullCallImage updateFullCall (fullGate call.updateBlockSite) (fullCall call.updateBlockSite) := by
  let stage := call.updateBlockSite
  let gate := fullGate stage
  have memory := descriptorMemory_fromCaller call
  have text := memory.text.segment (descriptorSail_fromCaller call) (by decide +kernel) rfl
  have reached := text.segment (callerBlockGate call) (by decide +kernel) rfl
  have initial := updateFromCaller call
  have early := emptyUpdate_effect call.updateEntered _ initial.abi.empty initial.descriptor.count
  have control := fullBlockGate_effect stage
  have fits : (messageBlocks call.message.bytes.data).length < 2^64 := by
    rw [Crypto.Reference.SHA512Digest.messageBlocks_length]
    have fit : call.message.bytes.data.size < 2^64 := call.caller.memory.countFits
    omega
  have valid : stage.reg 18#5 >>> 7 ≠ 0#64 := by
    rw [callerBlockCount call]
    intro zero
    have number := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at number
    exact nonempty number
  have atGate : gate.pc = stage.pc + 6#64 := control.cursor.trans (by rw [if_neg valid])
  have pc : gate.pc = base + 176#64 + 132#64 := by
    rw [atGate, show stage.pc = _ from early.cursor, memory.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have even : gate.pc.toNat % 2 = 0 := by
    rw [atGate, show stage.pc = _ from early.cursor]
    exact forwardEven _ 6 (forwardEven _ 98 memory.even (by decide)) (by decide)
  have split : image.take 46 ++ updateFullCallImage ++ image.drop 51 = image := by decide +kernel
  exact segmentFromLoadedText (base + 176#64) (image.take 46) updateFullCallImage (image.drop 51)
    updateFullCall pc even (by rw [split]; exact reached.loaded) 208 reached.ram reached.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

end Crypto.SHA512OneShot.RISCV64
