import Proofs.RISCV64.Generated.SailKzgFrPowDecode
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op instruction operands_retire valid)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open LeanRV64D

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem legal_wrapper_ops :
    (riscvInstructions.all fun bytes => (decodeChunk bytes).any valid) = true := by decide +kernel

theorem sail_certificate (machine : RegisterMachine) (index : Nat) (profile : DecodeProfile machine)
    (within : index < riscvInstructions.length) :
    ChunkImageDecodeAt instruction decodeChunk riscvInstructions machine index := by
  apply kzgfrpowDecodeAtStarts machine profile index
  rw [show checkedKzgFrPowStarts = List.range riscvInstructions.length from by decide +kernel]
  exact List.mem_range.mpr within

theorem legal_site {index : Nat} {op : Op} (within : index < riscvInstructions.length)
    (decoded : decodeChunk riscvInstructions[index]! = some op) : valid op = true := by
  have member : riscvInstructions[index]! ∈ riscvInstructions := by
    rw [getElem!_pos riscvInstructions index within]
    exact List.getElem_mem within
  simpa only [decoded, Option.any] using List.all_eq_true.mp legal_wrapper_ops _ member

theorem instruction_retires {machine : Machine} {cpu : CPU} {index : Nat} {ast : instruction} {op : Op}
    (within : index < riscvInstructions.length) (decoded : decodeChunk riscvInstructions[index]! = some op)
    (board : ScalarBoard machine) (view : StateAgrees machine cpu) (even : cpu.pc.toNat % 2 = 0)
    (permitted : OperandMemory cpu (op.accesses cpu))
    (projected : Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) = some op) :
    RetiresTo machine op.width ast (op.step cpu) :=
  operands_retire board view even (legal_site within decoded) permitted projected

end Crypto.Kzg.FrPow.RISCV64
