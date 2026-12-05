import Proofs.BlsFpPow.RISCVRetire
import Proofs.RISCV64.Generated.SailBlsFpPowDecode
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.BlsFpPow.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (CodeLoaded DecodedBytes)
open LeanRV64D

theorem instruction_fetch (op : Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | core instruction => exact Crypto.Poly1305.RISCV64.sail_head_fetch instruction s
  | shiftNibble | branchSigned => simp [Op.accesses, Op.width]

theorem certificate (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (inside : n < riscvInstructions.length) :
    ChunkImageDecodeAt project decodeChunk riscvInstructions m n := by
  apply blsfppowDecodeAtStarts m profile n
  have complete := Option.some.inj blsfppowDecodeStartsComplete
  rw [← complete]
  exact List.mem_range.mpr inside

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem fetched_retires {s : CPU} {m : Machine} {base : Addr} {off : Nat} {op : Op}
    (site : DecodedBytes decodeChunk Op.width riscvInstructions 0 off op)
    (position : s.pc = base + BitVec.ofNat 64 off)
    (image : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions)
    (place : ChunkCodePlacement riscvInstructions base s.mem)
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
  have listed : site.bytes ∈ riscvInstructions :=
    (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
  have valid : op.valid = true := by
    simpa [site.decoded] using List.all_eq_true.mp operand_forms site.bytes listed
  obtain ⟨next, performed, related, stable⟩ := retire board view even valid operands projection
  have hardware := stepScalar_of_fetch
    (board.fetch view.regs.pc view.ram fetchPlace) decoded board.compressed performed
  exact ⟨ast, next, decoded, projection, hardware, related, stable⟩

end Crypto.BlsFpPow.RISCV64
