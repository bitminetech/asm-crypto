import Proofs.SHA512OneShot.ARM64CallerBlockLoop

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)
open Crypto.SHA512Block.ARM64 (hashAddress blockProgram)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath LinkedReplay linkedInstruction)

private theorem blockCountFits {base : Word} (call : Invocation base) :
    (messageBlocks call.message.bytes.data).length < 2^64 := by
  rw [messageBlocks_length]
  have := call.caller.memory.countFits
  change call.message.bytes.size / 128 < 2^64
  omega

theorem callerUpdateBlocks {base : Word} (call : Invocation base) :
    UpdateBlockInput call.blockFront (messageBlocks call.message.bytes.data) :=
  ⟨callerBlockCount call, blockCountFits call, callerBlockLoop call⟩

set_option maxRecDepth 8192 in
theorem callerUpdateCompressorPath {base : Word} (call : Invocation base)
    (nonempty : messageBlocks call.message.bytes.data ≠ []) :
    LinkedPath (updateBlockEntry call.blockFront)
      (runCompressor (messageBlocks call.message.bytes.data).length (updateBlockEntry call.blockFront)) := by
  let s := call.blockFront
  let t := updateBlockEntry s
  let blocks := messageBlocks call.message.bytes.data
  have start := callerBlockSite call
  have gate := updateBlockGate_effect s
  have passed := fullCall_effect (updateGate s)
  have count : t.readReg64 .x2 = BitVec.ofNat 64 blocks.length := passed.count.trans (gate.count.trans (callerBlockCount call))
  have positive : s.readReg64 .x21 >>> 7 ≠ 0#64 := by
    intro zero
    have value := congrArg BitVec.toNat ((callerBlockCount call).symm.trans zero)
    change blocks.length % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt (blockCountFits call)] at value
    exact nonempty (List.length_eq_zero_iff.mp value)
  have pc : t.pc = base + 624#64 := by
    rw [show t.pc = _ from passed.target, show (updateGate s).pc = _ from gate.cursor, if_neg positive,
      show s.pc = _ from start.cursor, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have text : (blockProgram (base + 624#64)).CodeLoaded t.mem := by
    rw [show t.mem = _ from passed.memory, show (updateGate s).mem = _ from gate.memory]
    exact (callerCompressorMemory call).text
  have live : t.status = .Running := passed.status.trans (gate.status.trans start.live)
  have loop := callerBlockLoop call nonempty
  obtain ⟨_, _, execution, _, forms, _⟩ := runCompressor_tracePublic blocks blocks rfl (blockCountFits call)
    loop loop pc pc text text live live ⟨rfl, rfl, rfl, rfl⟩ rfl count count
  apply LinkedPath.from execution
  apply List.all_eq_true.mpr
  intro i member
  simp [linkedInstruction, List.all_eq_true.mp forms i member]

end Crypto.SHA512OneShot.ARM64
