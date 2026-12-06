import Proofs.AES128GCMAD.RISCVInitialCode

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded)

def associatedArgs : List Op :=
  [scalar (.load .double 29 20 8) 4, scalar (.add 29 29 20) 2, scalar (.load .double 30 20 16) 4,
    scalar (.add 12 0 29) 2, scalar (.add 13 0 30) 2, scalar (.addi 10 2 768) 2,
    scalar (.addi 11 2 704) 2, jal 0x1146]

def authenticationArgs : List Op :=
  [scalar (.add 12 0 23) 2, scalar (.add 13 0 22) 2,
    scalar (.addi 10 2 768) 2, scalar (.addi 11 2 704) 2, jal 0x113a]

set_option maxRecDepth 11000 in
theorem rv_hash_args : checkFragment 0xd8 associatedArgs = true ∧ checkFragment 0xee authenticationArgs = true := by
  decide +kernel

structure HashArguments (s out : CPU) (src count jump link : Addr) : Prop where
  pc : out.pc = s.pc + jump
  ra : out.reg 1#5 = s.pc + link
  stack : out.reg 2#5 = s.reg 2#5
  accum : out.reg 10#5 = s.reg 2#5 + 768#64
  key : out.reg 11#5 = s.reg 2#5 + 704#64
  input : out.reg 12#5 = src
  bytes : out.reg 13#5 = count
  mem : out.mem = s.mem
  work : ∀ r ∈ ([9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5] : List Reg), out.reg r = s.reg r

attribute [local irreducible] Arm64.Memory.read64

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2700000 in
theorem associated_args_effect (s : CPU) :
    HashArguments s (runDecoded associatedArgs s) (s.reg 20#5 + s.mem.read64 (s.reg 20#5 + 8#64))
      (s.mem.read64 (s.reg 20#5 + 16#64)) 0x1158 22 := by
  simp only [associatedArgs, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, jal, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, BitVec.zero_add]
  all_goals try rfl
  all_goals first | exact BitVec.add_comm _ _ | skip

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
theorem authentication_args_effect (s : CPU) :
    HashArguments s (runDecoded authenticationArgs s) (s.reg 23#5) (s.reg 22#5) 0x1142 12 := by
  simp only [authenticationArgs, runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, jal, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, if_false, if_true,
    BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, BitVec.zero_add]
  all_goals try rfl

end Crypto.AES128GCMAD.RISCV64
