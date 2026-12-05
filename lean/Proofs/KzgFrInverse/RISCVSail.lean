import Proofs.RISCV64.Generated.SailKzgFrInverseDecode
import Proofs.X25519Invert.RISCV64SailRetire

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op instruction operands_retire valid)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open LeanRV64D

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem legal_wrapper_ops :
    (linkedInstructions.all fun bytes => (decodeChunk bytes).any valid) = true := by decide +kernel

theorem sail_certificate (machine : RegisterMachine) (index : Nat) (profile : DecodeProfile machine)
    (within : index < linkedInstructions.length) :
    ChunkImageDecodeAt instruction decodeChunk linkedInstructions machine index := by
  apply kzgFrInverseDecode machine profile index
  rw [show kzgFrInverseStarts = List.range linkedInstructions.length from by decide +kernel]
  exact List.mem_range.mpr within

theorem legal_site {index : Nat} {op : Op} (within : index < linkedInstructions.length)
    (decoded : decodeChunk linkedInstructions[index]! = some op) : valid op = true := by
  have member : linkedInstructions[index]! ∈ linkedInstructions := by
    rw [getElem!_pos linkedInstructions index within]
    exact List.getElem_mem within
  simpa only [decoded, Option.any] using List.all_eq_true.mp legal_wrapper_ops _ member

theorem instruction_retires {machine : Machine} {cpu : CPU} {index : Nat} {ast : instruction} {op : Op}
    (within : index < linkedInstructions.length) (decoded : decodeChunk linkedInstructions[index]! = some op)
    (board : ScalarBoard machine) (view : StateAgrees machine cpu) (even : cpu.pc.toNat % 2 = 0)
    (permitted : OperandMemory cpu (op.accesses cpu))
    (projected : Crypto.X25519.Invert.RISCV64.instruction (op.width, ast) = some op) :
    RetiresTo machine op.width ast (op.step cpu) :=
  operands_retire board view even (legal_site within decoded) permitted projected

end Crypto.Kzg.FrInverse.RISCV64
