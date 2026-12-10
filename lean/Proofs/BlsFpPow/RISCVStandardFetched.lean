import Proofs.BlsFpPow.RISCVStandardCalls
import Proofs.BlsFpPow.RISCVFetched
import Proofs.RISCV64.Generated.SailBlsFpPowStandardDecode
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op project instruction_fetch retire)


open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open LeanRV64D

theorem certificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (inside : n < Crypto.BlsFpPow.Standard.riscvInstructions.length) :
    ChunkImageDecodeAt project decodeChunk Crypto.BlsFpPow.Standard.riscvInstructions m n := by
  apply blsfppowstandardDecodeAtStarts m profile n
  have complete := Option.some.inj blsfppowstandardDecodeStartsComplete
  rw [← complete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem fetched_retires {s : CPU} {m : Machine} {base : Addr} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width Crypto.BlsFpPow.Standard.riscvInstructions 0 off op)
    (position : s.pc = base + BitVec.ofNat 64 off)
    (image : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base Crypto.BlsFpPow.Standard.riscvInstructions)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem)
    (operands : OperandMemory s (op.accesses s)) (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ ast next, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      project (op.width, ast) = some op ∧ stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  have allowed := List.all_eq_true.mp operands.permitted _ (instruction_fetch op s)
  have even : s.pc.toNat % 2 = 0 := by
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at allowed
    exact allowed.1
  obtain ⟨packed, fetchPlace⟩ := place.site_fetch site position even
  obtain ⟨ast, decoded, projection⟩ := certified_packed_chunk_fetched site image position packed
    (certificate m site.before.length board.decode (DecodedBytes.live_chunk site image).1)
  have listed : site.bytes ∈ Crypto.BlsFpPow.Standard.riscvInstructions :=
    (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
  have valid : op.valid = true := by
    simpa [site.decoded] using List.all_eq_true.mp operand_forms site.bytes listed
  obtain ⟨next, performed, related, stable⟩ := retire board view even valid operands projection
  have hardware := stepScalar_of_fetch
    (board.fetch view.regs.pc view.ram fetchPlace) decoded board.compressed performed
  exact ⟨ast, next, decoded, projection, hardware, related, stable⟩

end Crypto.BlsFpPow.RISCV64.Standard
