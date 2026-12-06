import Proofs.SHA512Block.RISCV64SeedDigestWord

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512SeedImage.RISCV64 (final)

def digestLoad : List Op :=
  [scalar (.add 6 8 5) 4, scalar (.load .double 7 6 0) 4, scalar (.add 28 9 5) 4,
    scalar (.addi 28 28 7#64) 2, scalar (.addi 29 0 8#64) 2]

def digestAdvance : List Op :=
  [scalar (.addi 5 5 8#64) 2, scalar (.addi 6 0 64#64) 4, scalar (.branch .ltu 5 6 (-38#64)) 4]

def digestLoadImage := (final.drop 77).take 5
def digestAdvanceImage := (final.drop 87).take 3

theorem digestOuter_decodes :
    digestLoadImage.mapM decodeChunk = some digestLoad ∧
      digestAdvanceImage.mapM decodeChunk = some digestAdvance := by decide +kernel

structure DigestLoadView (s out : CPU) : Prop where
  word : out.reg 7#5 = s.mem.read64 (s.reg 8#5 + s.reg 5#5)
  cursor : out.reg 28#5 = s.reg 9#5 + s.reg 5#5 + 7#64
  count : out.reg 29#5 = 8#64
  pc : out.pc = s.pc + 16#64
  memory : out.mem = s.mem
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  index : out.reg 5#5 = s.reg 5#5
  stack : out.reg 2#5 = s.reg 2#5

theorem digestLoad_effect (s : CPU) : DigestLoadView s (execute digestLoad s) := by
  constructor <;> simp (config := {decide := true}) [digestLoad, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

private theorem digestBranch : ∀ i : Fin 8,
    Branch.taken .ltu (BitVec.ofNat 64 (8 * (i.val + 1))) 64#64 = decide (i.val + 1 < 8) :=
  by decide +kernel

private theorem digestIndex : ∀ i : Fin 8,
    BitVec.ofNat 64 (8 * i.val) + 8#64 = BitVec.ofNat 64 (8 * (i.val + 1)) := by decide +kernel

structure DigestAdvanceView (s out : CPU) (i : Fin 8) : Prop where
  pc : out.pc = s.pc + (if i.val + 1 < 8 then -32#64 else 10#64)
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1))
  memory : out.mem = s.mem
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5

theorem digestAdvance_effect (s : CPU) (i : Fin 8) (k : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    DigestAdvanceView s (execute digestAdvance s) i := by
  have read : s.regs[5] = BitVec.ofNat 64 (8 * i.val) := by simpa [CPU.reg] using k
  by_cases continueLoop : i.val + 1 < 8 <;>
    constructor <;> simp (config := {decide := true}) [digestAdvance, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc, digestBranch i, digestIndex i, read, continueLoop]

def emitDigestWord (s : CPU) := execute digestAdvance (digestWordRun (execute digestLoad s) 8)

structure DigestEmitWordView (s out : CPU) (i : Fin 8) : Prop where
  memory : out.mem = writeBigWordPrefix s.mem (s.reg 9#5 + BitVec.ofNat 64 (8 * i.val) + 7#64)
    (s.mem.read64 (s.reg 8#5 + BitVec.ofNat 64 (8 * i.val))) 8
  pc : out.pc = s.pc + (if i.val + 1 < 8 then 0#64 else 42#64)
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1))
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  stack : out.reg 2#5 = s.reg 2#5

set_option maxRecDepth 8192 in
theorem emitDigestWord_effect (s : CPU) (i : Fin 8) (index : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    DigestEmitWordView s (emitDigestWord s) i := by
  let loaded := execute digestLoad s
  let emitted := digestWordRun loaded 8
  have part := digestLoad_effect s
  have emittedView := digestWord_effect loaded part.count 8 (by decide)
  have finish := digestAdvance_effect emitted i (emittedView.outerIndex.trans (part.index.trans index))
  refine ⟨?_, ?_, finish.index, finish.context.trans (emittedView.context.trans part.context),
    finish.output.trans (emittedView.output.trans part.output), finish.stack.trans (emittedView.stack.trans part.stack)⟩
  · change (execute digestAdvance emitted).mem = _
    rw [finish.memory, show emitted.mem = _ from emittedView.memory, show loaded.mem = _ from part.memory,
      show loaded.reg 28#5 = _ from part.cursor, show loaded.reg 7#5 = _ from part.word, index]
  · have bytePC : emitted.pc = loaded.pc + 16#64 := emittedView.pc
    have loadPC : loaded.pc = s.pc + 16#64 := part.pc
    change (execute digestAdvance emitted).pc = _
    rw [finish.pc, bytePC, loadPC, BitVec.add_assoc, BitVec.add_assoc]
    split <;> rfl

end Crypto.SHA512Block.RISCV64
