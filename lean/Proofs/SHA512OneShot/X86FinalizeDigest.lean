import Proofs.SHA512OneShot.X86FinalizeBlocks
import Proofs.SHA512OneShot.X86LengthEncoding
import Proofs.SHA512Block.X86SeedDigestReference

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.X86_64 (read64_write64)
open Crypto.SHA512Block.X86_64 (finalLengthDone finalLengthReady finalLengthStore_effect finalCompressArgs finalEmitCode
  finalEmit_effect finalEmit_live finalEmit_reference finalEmit_pc digestAddress inputHash hashAddress)
open Crypto.Reference.SHA512Block (Block compress)

def lastEntry (s : Cpu) :=
  step ⟨.call (.rel 116#64), 5⟩ (run finalCompressArgs (finalLengthDone s))

def lastReturned (s : Cpu) := runCompressor 1 (lastEntry s)
def finalDigest (s : Cpu) := run finalEmitCode (lastReturned s)

structure FinalDigestInput (s : Cpu) (count : Val) (last : Block) : Prop where
  live : s.ms = none
  length : s.mem.readSize .q (s.regs.get .rbx + 64#64) = count
  linked : canonical (s.rip + 163#64) = true
  compressed : CompressorInput (lastEntry s) [last]
  separate : ∀ i j : Fin 8, 64 ≤
    (s.regs.get .rbx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.regs.get .rbp).toNat

structure FinalDigestResult (s out : Cpu) (last : Block) : Prop where
  cursor : out.rip = s.rip + 134#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  digest : ∀ i : Fin 64, out.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val) =
    (compress last (inputHash (lastEntry s))).bytes[i.val].toBitVec

set_option maxRecDepth 8192 in
attribute [local irreducible] runCompressor in
theorem finalDigest_result (s : Cpu) (count : Val) (last : Block) (ready : FinalDigestInput s count last) :
    FinalDigestResult s (finalDigest s) last := by
  let write := finalLengthDone s
  let entered := lastEntry s
  let returned := lastReturned s
  let out := finalDigest s
  have read := lengthRead_effect s ready.live count ready.length
  have stored := finalLengthStore_effect (finalLengthReady s) read.live
  have lengthPC : write.rip = s.rip + 31#64 := by
    rw [show write.rip = _ from stored.pc, read.pc, BitVec.add_assoc]
    rfl
  have kept (r : GPR) (a : r ≠ .rax) (d : r ≠ .rdx) : write.regs.get r = s.regs.get r :=
    length_keepsReg s ready.live count ready.length r a d
  have launch := finalCall_effect write 116#64 stored.live (by
    rw [lengthPC, BitVec.add_assoc, BitVec.add_assoc]
    exact ready.linked)
  have core : CompressorResult entered returned [last] := runCompressor_result entered [last] ready.compressed
  have pc : returned.rip = s.rip + 47#64 := by
    rw [show returned.rip = _ from core.cursor, show entered.mem = _ from launch.memory,
      show entered.regs.get .rsp = _ from launch.stack, read64_write64, lengthPC, BitVec.add_assoc]
    rfl
  have ctx : returned.regs.get .rbx = s.regs.get .rbx :=
    (core.saved 0).trans (launch.context.trans (kept _ (by decide) (by decide)))
  have dst : returned.regs.get .rbp = s.regs.get .rbp :=
    (core.saved 1).trans (launch.result.trans (kept _ (by decide) (by decide)))
  have away (i j : Fin 8) :
      64 ≤ (digestAddress returned i.val + BitVec.ofNat 64 j.val - returned.regs.get .rbp).toNat := by
    unfold digestAddress
    rw [ctx, dst]
    exact ready.separate i j
  have data (i : Fin 8) : returned.mem.readSize .q (digestAddress returned i.val) =
      (compress last (inputHash entered)).words.get i := by
    have here : digestAddress returned i.val = hashAddress entered + BitVec.ofNat 64 (8 * i.val) := by
      unfold digestAddress hashAddress
      rw [ctx, show entered.regs.get .rdi = _ from launch.hash, kept _ (by decide) (by decide)]
    rw [here]
    exact core.digest i
  have output := finalEmit_effect returned core.live away
  refine ⟨?_, ?_, finalEmit_live returned core.live, ?_⟩
  · change (run finalEmitCode returned).rip = _
    rw [finalEmit_pc returned core.live, pc, BitVec.add_assoc]
    rfl
  · change (run finalEmitCode returned).regs.get .rsp = _
    rw [show (run finalEmitCode returned).regs.get .rsp = _ from output.stack,
      show returned.regs.get .rsp = _ from core.stack, show entered.regs.get .rsp = _ from launch.stack,
      BitVec.sub_add_cancel, kept _ (by decide) (by decide)]
  · intro i
    have bytes := finalEmit_reference returned core.live away _ data i
    rw [dst] at bytes
    exact bytes

end Crypto.SHA512OneShot.X86_64
