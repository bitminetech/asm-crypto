import Proofs.AES128GHASH.RISCV64.Fragment
import Proofs.AES128GHASH.RISCV64.SailRetire
import Proofs.AES128GHASH.RISCV64.CycleCerts
import Proofs.RISCV64.SailChunkRun

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (DecodedBytes)

theorem cycle_step_in_sail {base : Addr} {s : CPU} {op : GhashOp} {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m s) (code : loaded base s)
    (place : ChunkCodePlacement imageBytes base s.mem)
    {off : Nat} (inside : 0x208 ≤ off ∧ off < 0x24c)
    (pc : s.pc = base + BitVec.ofNat 64 off) (parsed : decodeAt off = some op)
    (registered : op.fetchOnly = true) (ordinary : op.ordinary = true)
    (grants : (op.accesses s).all (Crypto.RISCV64.Access.permitted s.mem) = true) :
    ∃ ast next, projectGhash (op.width, ast) = some op ∧
      stepScalar.run m = .ok (some ast) next ∧ StateAgrees next (op.step s) ∧ SystemRegistersAgree m next := by
  have accesses := (op.register_effect registered s).1
  have fetchOwned : (Crypto.RISCV64.Access.fetch s.pc op.width).permitted s.mem = true := by
    simpa [accesses] using grants
  have even : s.pc.toNat % 2 = 0 := by
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetchOwned).1
  obtain ⟨site⟩ := declared_site parsed
  obtain ⟨packed, placed⟩ := place.site_fetch site pc even
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code pc packed
    (cycle_site_decode site inside.1 inside.2 m board.decode)
  have operands : OperandMemory s (op.accesses s) := by
    refine ⟨grants, ?_⟩
    intro access belongs kind
    have onlyFetch : access = Crypto.RISCV64.Access.fetch s.pc op.width :=
      List.mem_singleton.mp (accesses ▸ belongs)
    subst access
    cases kind
  obtain ⟨next, retired, agreement, system⟩ := op.retires board view even ordinary operands projected
  have step := stepScalar_of_fetch (board.fetch view.regs.pc view.ram placed) decoded board.compressed retired
  exact ⟨ast, next, projected, step, agreement, system⟩

#print axioms cycle_step_in_sail
end AES128GHASH.RV64
