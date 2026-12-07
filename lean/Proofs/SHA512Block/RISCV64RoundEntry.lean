import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64FeedForward

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.Reference.SHA512Block (State)

def startReadWords : List Op :=
  (List.range 8).map fun i => scalar (.load .double (workingReg i) 10#5 (BitVec.ofNat 64 (8*i)))
    (if i < 2 then 2 else 4)

def startCursors : List Op :=
  [scalar (.auipc 24 0#64) 4, scalar (.addi 24 24 0x51a#64) 4,
    scalar (.add 25 0 2) 2, scalar (.addi 26 0 10#64) 2]

def roundEntryCode : List Op := startReadWords ++ startCursors

set_option maxRecDepth 8192 in
theorem roundEntry_decodes :
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 60).take 12).mapM decodeChunk) =
      some roundEntryCode := by decide +kernel

def inputHash (s : CPU) : State :=
  let p := s.reg 10#5
  ⟨s.mem.read64 p, s.mem.read64 (p + 8#64), s.mem.read64 (p + 16#64),
    s.mem.read64 (p + 24#64), s.mem.read64 (p + 32#64), s.mem.read64 (p + 40#64),
    s.mem.read64 (p + 48#64), s.mem.read64 (p + 56#64)⟩

set_option maxRecDepth 4096 in
private theorem load_hash (s : CPU) :
    let out := execute startReadWords s
    workingState out = inputHash s ∧ out.mem = s.mem ∧ out.pc = s.pc + 28#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 12#5 = s.reg 12#5 := by
  simp (config := {decide := true}) [startReadWords, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load,
    workingReg, workingState, inputHash, List.range_succ, BitVec.add_assoc]

set_option maxRecDepth 4096 in
private theorem setup_rounds (s : CPU) :
    let out := execute startCursors s
    workingState out = workingState s ∧ out.mem = s.mem ∧
      out.reg 24#5 = s.pc + 0x51a#64 ∧ out.reg 25#5 = s.reg 2#5 ∧ out.reg 26#5 = 10#64 ∧
      out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 12#5 = s.reg 12#5 := by
  simp (config := {decide := true}) [startCursors, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    workingState, BitVec.add_assoc]

attribute [local irreducible] startReadWords startCursors

theorem roundEntry_effect (s : CPU) :
    let out := execute roundEntryCode s
    workingState out = inputHash s ∧ out.mem = s.mem ∧ out.pc = s.pc + 40#64 ∧
      out.reg 24#5 = s.pc + 0x536#64 ∧ out.reg 25#5 = s.reg 2#5 ∧ out.reg 26#5 = 10#64 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 12#5 = s.reg 12#5 := by
  simp only [roundEntryCode, execute_append]
  obtain ⟨state, memory, pc, stack, hash, blocks⟩ := load_hash s
  obtain ⟨state', memory', table', schedule', rounds', pc', stack', hash', blocks'⟩ :=
    setup_rounds (execute startReadWords s)
  refine ⟨state'.trans state, memory'.trans memory, ?_, ?_, schedule'.trans stack, rounds',
    stack'.trans stack, hash'.trans hash, blocks'.trans blocks⟩
  · rw [pc', pc, BitVec.add_assoc]
    rfl
  · rw [table', pc, BitVec.add_assoc]
    rfl

end Crypto.SHA512Block.RISCV64
