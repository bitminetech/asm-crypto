import Proofs.AES128GHASH.RISCV64.CycleCerts
import Proofs.AES128GHASH.RISCV64.SailRetire
import Proofs.RISCV64.SailChunkRun

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)

/-- Retire an instruction certified against its exact linked bytes, with memory
    permissions and RAM placement covering every modeled operand. -/
theorem native_site {base : Addr} {s : CPU} {op : GhashOp} {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m s) (code : loaded base s)
    (place : ChunkCodePlacement imageBytes base s.mem)
    {off : Nat} (pc : s.pc = base + BitVec.ofNat 64 off)
    (site : DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op)
    (certified : DecodeAtIndex m site.before.length)
    (ordinary : op.ordinary = true)
    (fetchOwned : (Crypto.RISCV64.Access.fetch s.pc op.width).permitted s.mem = true)
    (operands : OperandMemory s (op.accesses s)) :
    ∃ ast next, projectGhash (op.width, ast) = some op ∧
      stepScalar.run m = .ok (some ast) next ∧
      StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  have even : s.pc.toNat % 2 = 0 :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetchOwned).1
  obtain ⟨packed, placed⟩ := place.site_fetch site pc even
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code pc packed certified
  obtain ⟨next, retired, agreement, system⟩ := op.retires board view even ordinary operands projected
  have step := stepScalar_of_fetch (board.fetch view.regs.pc view.ram placed) decoded board.compressed retired
  exact ⟨ast, next, projected, step, agreement, system⟩

#print axioms native_site
end AES128GHASH.RV64
