import Proofs.BlsFp2Sgn0.RISCVBody
import Proofs.BlsFpCanonical.RISCVFrame

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFpCanonical.RISCV64 (frameBase frame_enter framed frameMemory)

def firstArgs : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2, scalar (.add 10 0 2) 2, scalar (.add 11 0 18) 2]

def readyFirst (s : CPU) : CPU :=
  {(((s.put 9#5 (s.reg 10#5)).put 18#5 (s.reg 11#5)).put 10#5 (s.reg 2#5)).put 11#5 (s.reg 11#5)
    with pc := s.pc + 8#64}

theorem execute_append (first rest : List Op) (s : CPU) :
    execute (first ++ rest) s = execute rest (execute first s) := List.foldl_append

private theorem first_args (s : CPU) : execute firstArgs s = readyFirst s := by
  simp (config := {decide := true}) [firstArgs, readyFirst, execute, scalar, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    BitVec.add_assoc]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, BitVec.zero_add]
  simp [CPU.advance, CPU.put, BitVec.add_assoc]

theorem first_ready (s : CPU) : execute beforeFirst s = readyFirst (framed s) := by
  change execute (Crypto.BlsFpCanonical.RISCV64.prologue.map Op.core ++ firstArgs) s = _
  rw [execute_append, lift_execute, frame_enter, first_args]
  rfl

structure FirstFacts (s : CPU) : Prop where
  stack : (readyFirst (framed s)).reg 2#5 = frameBase s
  lowInput : (readyFirst (framed s)).reg 11#5 = s.reg 11#5
  savedInput : (readyFirst (framed s)).reg 18#5 = s.reg 11#5
  scratch : (readyFirst (framed s)).reg 10#5 = frameBase s
  output : (readyFirst (framed s)).reg 9#5 = s.reg 10#5
  memory : (readyFirst (framed s)).mem = frameMemory s
  pc : (readyFirst (framed s)).pc = s.pc + 36#64

theorem first_facts (s : CPU) : FirstFacts s := by
  constructor <;> simp (config := {decide := true}) [readyFirst, framed, CPU.reg, CPU.put, BitVec.add_assoc]

def canonicalBase (base : Addr) := base + BitVec.ofInt 64 riscvCanonicalDelta

theorem first_edge (base : Addr) (s : CPU) (pc : s.pc = base + 36#64) :
    firstCall.step s = {s.put 1#5 (base + 40#64) with pc := canonicalBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvCanonicalDelta - 36)} = _
  rw [pc, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem second_edge (base : Addr) (s : CPU) (pc : s.pc = base + 78#64) :
    secondCall.step s = {s.put 1#5 (base + 82#64) with pc := canonicalBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvCanonicalDelta - 78)} = _
  rw [pc, canonicalBase, BitVec.add_assoc, BitVec.add_assoc]
  rfl

end Crypto.BlsFp2Sgn0.RISCV64
