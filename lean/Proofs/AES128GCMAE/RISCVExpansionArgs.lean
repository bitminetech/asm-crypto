import Proofs.AES128GCMAE.RISCVResources
import Proofs.AES128CTR.RISCV64ExpandRegions

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants expandPC)
open Crypto.Reference (gcmRequired)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def expansionArgs : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 2) 2, .core (.core (.core (.jal 1 0x4e0)))]

set_option maxRecDepth 11000 in
theorem expansion_args_bound : checkFragment 0x5c expansionArgs = true := by decide +kernel

structure PlacedExpansion {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = expandPC (aesBase base) 0
  link : s.reg 1#5 = wrapperPC base 0x64
  stack : s.reg 2#5 = wrapperStack call.cpu
  key : s.reg 10#5 = call.cpu.reg 10#5
  schedule : s.reg 11#5 = wrapperStack call.cpu
  iv : s.reg 18#5 = call.cpu.reg 11#5
  input : s.reg 19#5 = call.cpu.reg 12#5
  associated : s.reg 20#5 = call.cpu.reg 13#5
  output : s.reg 21#5 = call.cpu.reg 14#5
  count : s.reg 22#5 = wrapperInputCount call.cpu
  memory : s.mem = wrapperSavedMemory call.cpu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3400000 in
private theorem expansion_shape (ready : CPU) :
    runDecoded expansionArgs ready = (((ready.advance 0x4e4).put 10 (ready.reg 9)).put 11 (ready.reg 2)).put 1 (ready.pc + 8#64) := by
    simp (config := {decide := true}) [expansionArgs, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_zero, BitVec.add_assoc]
    simp [CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

attribute [local irreducible] wrapperGuard

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem expansion_arguments {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    let ready := wrapperGuard call.cpu
    let child := runDecoded expansionArgs ready
    ready.pc = wrapperPC base 0x5c ∧ DataGrants expansionArgs ready ∧ PlacedExpansion call child := by
  let ready := wrapperGuard call.cpu
  let child := runDecoded expansionArgs ready
  obtain ⟨guard, cursor⟩ := wrapper_guard_effect base call.cpu call.pc (wrapper_header_read call)
  have enough : ¬(wrapperOutputCapacity call.cpu).toNat < 40 + (wrapperInputCount call.cpu).toNat := by
    rw [input_count call]
    unfold gcmRequired at room
    omega
  have pc : ready.pc = wrapperPC base 0x5c := by simpa only [if_neg enough] using cursor
  have shape : child = _ := expansion_shape ready
  refine ⟨pc, ⟨rfl, rfl, rfl, trivial⟩, ?_⟩
  change PlacedExpansion call child
  rw [shape]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, guard.memory⟩
  all_goals simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, if_false, if_true, pc, wrapper_pc_plus]
  all_goals first
    | exact guard.stack
    | exact guard.key
    | exact guard.counter
    | exact guard.input
    | exact guard.associated
    | exact guard.target
    | exact guard.count
    | simp [wrapperPC, expandPC, aesBase, Crypto.AES128CTR.RISCV64.expandOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

end Crypto.AES128GCMAE.RISCV64
