import Proofs.AES128GCMAD.RISCVBounds
import Proofs.AES128CTR.RISCV64ExpandRegions

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants expandPC)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def expansionArgs : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 2) 2, .core (.core (.core (.jal 1 0x256)))]

set_option maxRecDepth 11000 in
theorem expansion_args_bound : checkFragment 0x66 expansionArgs = true := by decide +kernel

structure PlacedExpansion {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = expandPC (aesBase base) 0
  link : s.reg 1#5 = wrapperPC base 0x6e
  stack : s.reg 2#5 = wrapperStack call.cpu
  key : s.reg 10#5 = call.cpu.reg 10#5
  schedule : s.reg 11#5 = wrapperStack call.cpu
  work : WorkRegisters call s
  memory : s.mem = wrapperSavedMemory call.cpu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3400000 in
private theorem expansion_shape (ready : CPU) :
    runDecoded expansionArgs ready = (((ready.advance 0x25a).put 10 (ready.reg 9)).put 11 (ready.reg 2)).put 1 (ready.pc + 8#64) := by
  simp (config := {decide := true}) [expansionArgs, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero, BitVec.add_assoc]
  simp [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

attribute [local irreducible] runDecoded

set_option maxRecDepth 10000 in
theorem expansion_arguments {base : Addr} (call : Invocation base) {s : CPU} (ready : ReadyForAuth call s) :
    PlacedExpansion call (runDecoded expansionArgs s) := by
  rw [expansion_shape]
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ready.memory⟩
  all_goals simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, if_false, if_true, ready.pc, wrapper_pc_plus]
  all_goals first
    | exact ready.stack
    | exact ready.work.arguments.key
    | exact ready.work.arguments.nonce
    | exact ready.work.arguments.sealed
    | exact ready.work.arguments.associated
    | exact ready.work.arguments.output
    | exact ready.work.count
    | simp [wrapperPC, expandPC, aesBase, Crypto.AES128CTR.RISCV64.expandOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128GCMAD.RISCV64
