import Proofs.SHA512OneShot.ARM64CompressorResult
import Proofs.SHA512OneShot.ARM64UpdateControl

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Block Word compress)
open Crypto.SHA512Block.ARM64 (updateShortCode updateTailArgsCode hashAddress inputHash digestWord)

def updateGate (s : Arm64.State) := runDecoded updateShortCode s
def updateBlockEntry (s : Arm64.State) := runDecoded fullCall (updateGate s)

def updateAfterBlocks (blocks : List Block) (s : Arm64.State) :=
  if blocks.isEmpty then updateGate s else runCompressor blocks.length (updateBlockEntry s)

def updateTailEntry (blocks : List Block) (s : Arm64.State) :=
  runDecoded updateTailArgsCode (updateAfterBlocks blocks s)

def updateHash (s : Arm64.State) :=
  inputHash (s.writeReg64 .x0 (s.readReg64 .x19))

theorem hashUpdateAddress (s : Arm64.State) (value : Word) :
    hashAddress (s.writeReg64 .x0 value) = value := rfl

theorem hashUpdateMemory (s : Arm64.State) (value : Word) :
    (s.writeReg64 .x0 value).mem = s.mem := rfl

structure UpdateBlockInput (s : Arm64.State) (blocks : List Block) : Prop where
  count : s.readReg64 .x21 >>> 7 = BitVec.ofNat 64 blocks.length
  fits : blocks.length < 2 ^ 64
  compression : blocks ≠ [] → LoopInputs blocks (prepared (updateBlockEntry s))

structure UpdateBlockResult (s out : Arm64.State) (blocks : List Block) : Prop where
  count : out.readReg64 .x10 = s.readReg64 .x21 &&& 127#64
  target : out.readReg64 .x11 = s.readReg64 .x19 + 72#64
  source : out.readReg64 .x20 = s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7)
  context : out.readReg64 .x19 = s.readReg64 .x19
  stack : out.sp = s.sp
  cursor : out.pc = s.pc + 32#64
  digest : updateHash out = blocks.foldl (fun h b => compress b h) (updateHash s)
  outside : ∀ p, (blocks ≠ [] → 640 ≤ (p - (s.sp - 640#64)).toNat) →
    64 ≤ (p - s.readReg64 .x19).toNat → out.mem.cells p = s.mem.cells p

private theorem sameHash {s t : Arm64.State} (regs : s.readReg64 .x19 = t.readReg64 .x19) (mem : s.mem = t.mem) :
    updateHash s = updateHash t := by
  change inputHash (s.writeReg64 .x0 (s.readReg64 .x19)) = inputHash (t.writeReg64 .x0 (t.readReg64 .x19))
  simp only [inputHash, digestWord, hashUpdateAddress, hashUpdateMemory, regs, mem]

set_option maxRecDepth 8192 in
theorem updateTailEntry_result (s : Arm64.State) (blocks : List Block) (ready : UpdateBlockInput s blocks) :
    UpdateBlockResult s (updateTailEntry blocks s) blocks := by
  let gate := updateGate s
  let target := updateBlockEntry s
  let after := updateAfterBlocks blocks s
  let out := updateTailEntry blocks s
  have gated := updateBlockGate_effect s
  have shared : gate.readReg64 .x2 = BitVec.ofNat 64 blocks.length := gated.count.trans ready.count
  have tail := tailArguments_effect after
  have compose (len : after.readReg64 .x21 = s.readReg64 .x21)
      (ctx : after.readReg64 .x19 = s.readReg64 .x19)
      (src : after.readReg64 .x20 = s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7))
      (sp : after.sp = s.sp) (pc : after.pc = s.pc + 24#64)
      (hash : updateHash after = blocks.foldl (fun h b => compress b h) (updateHash s))
      (frame : ∀ p, (blocks ≠ [] → 640 ≤ (p - (s.sp - 640#64)).toNat) →
        64 ≤ (p - s.readReg64 .x19).toNat → after.mem.cells p = s.mem.cells p) :
      UpdateBlockResult s out blocks := by
    refine ⟨?_, ?_, tail.source.trans src, tail.context.trans ctx, tail.stack.trans sp, ?_,
      (sameHash tail.context tail.memory).trans hash, ?_⟩
    · rw [show out.readReg64 .x10 = _ from tail.count, len]
    · rw [show out.readReg64 .x11 = _ from tail.target, ctx]
    · rw [show out.pc = _ from tail.cursor, pc, BitVec.add_assoc]
      rfl
    · intro pos apart digestApart
      exact (congrArg (fun m => m.cells pos) tail.memory).trans (frame pos apart digestApart)
  cases blocks with
  | nil =>
    have reduced : after = gate := rfl
    have zero : s.readReg64 .x21 >>> 7 = 0#64 := ready.count
    apply compose
    · exact gated.length
    · exact gated.context
    · change after.readReg64 .x20 = s.readReg64 .x20 + 0#64
      rw [BitVec.add_zero]
      exact gated.source
    · exact gated.stack
    · rw [reduced, show gate.pc = _ from gated.cursor, if_pos zero]
    · exact sameHash gated.context gated.memory
    · intro pos _ _
      exact congrArg (fun m => m.cells pos) gated.memory
  | cons b rest =>
    let bs := b :: rest
    have present : bs ≠ [] := List.cons_ne_nil _ _
    have nonzero : s.readReg64 .x21 >>> 7 ≠ 0#64 := by
      intro z
      have nat := congrArg BitVec.toNat (ready.count.symm.trans z)
      change bs.length % 2^64 = 0 at nat
      rw [Nat.mod_eq_of_lt ready.fits] at nat
      exact present (List.length_eq_zero_iff.mp nat)
    have called := fullCall_effect gate
    have summary := runCompressor_result bs target (ready.compression present) (called.count.trans shared)
    have reduced : after = runCompressor bs.length target := rfl
    have length : after.readReg64 .x21 = target.readReg64 .x21 := summary.registers.regs 21 (by decide)
    have context : after.readReg64 .x19 = target.readReg64 .x19 := summary.registers.regs 19 (by decide)
    have source : after.readReg64 .x20 = target.readReg64 .x20 := summary.registers.regs 20 (by decide)
    have inHash : inputHash target = updateHash s := by
      have addr : hashAddress target = s.readReg64 .x19 := called.hash.trans gated.context
      have mem : target.mem = s.mem := called.memory.trans gated.memory
      simp only [updateHash, inputHash, digestWord, addr, mem, hashUpdateAddress, hashUpdateMemory]
    have outHash : updateHash after = inputHash after := by
      have outAddr : hashAddress after = hashAddress target :=
        compressor_context bs target (ready.compression present) (called.count.trans shared)
      have same : hashAddress after = after.readReg64 .x19 :=
        outAddr.trans (called.hash.trans (context.trans called.context).symm)
      simp only [updateHash, inputHash, digestWord, hashUpdateAddress, hashUpdateMemory, same]
    have actual : target.sp = s.sp := called.stack.trans gated.stack
    apply compose
    · exact length.trans (called.length.trans gated.length)
    · exact context.trans (called.context.trans gated.context)
    · rw [source, show target.readReg64 .x20 = _ from called.nextSource,
        show gate.readReg64 .x20 = _ from gated.source, shared]
    · exact summary.stack.trans actual
    · rw [reduced, summary.cursor, show target.readReg64 .lr = _ from called.link,
        show gate.pc = _ from gated.cursor, if_neg nonzero, BitVec.add_assoc]
      rfl
    · exact outHash.trans (summary.hash.trans (congrArg (fun h => bs.foldl (fun v b => compress b v) h) inHash))
    · intro pos apart hashApart
      exact (summary.outside pos (by rw [actual]; exact apart present)
        (by rw [show hashAddress target = _ from called.hash, show gate.readReg64 .x19 = _ from gated.context]; exact hashApart)).trans
          (congrArg (fun m => m.cells pos) (called.memory.trans gated.memory))

end Crypto.SHA512OneShot.ARM64
