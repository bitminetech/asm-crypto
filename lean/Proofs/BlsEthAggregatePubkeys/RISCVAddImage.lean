import Proofs.BlsEthAggregatePubkeys.RISCVGeometry

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.BlsG1AddAffine.RISCV64 (extent poolRegion)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)
open Crypto.BlsAggregateKeys.RISCV64 (anchor AdditionImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

variable {s : Session} {t : Position}

theorem Arrived.static (h : Arrived s t) (p : Addr) (shared : (BlsAggregateKeys.RISCV64.sc (childAt s.cpu)).shared p) :
    t.cpu.mem.cells p = (childAt s.cpu).mem.cells p := by
  rw [child_mem];exact h.active.static p (.inr (.inl shared))

theorem Arrived.addition (h : Arrived s t) : AdditionImage t.cpu := by
  have r := s.res.addition
  have cells (j : BlsG1AddAffine.RISCV64.Image) (n) (hn : n < byteLength j.bytes + 2) :
      t.cpu.mem.cells (j.addr (anchor (childAt s.cpu)) + BitVec.ofNat 64 n) =
        (childAt s.cpu).mem.cells (j.addr (anchor (childAt s.cpu)) + BitVec.ofNat 64 n) :=
    h.static _ (.inl (.inr (.inl ⟨j,caller_region_contains_offset (extent (anchor (childAt s.cpu)) j)
      (r.windows j).noWrap n hn⟩)))
  have pool (op) (p) (hit : (poolRegion (anchor (childAt s.cpu)) op).Contains p) :
      t.cpu.mem.cells p = (childAt s.cpu).mem.cells p :=
    h.static p (.inl (.inr (.inr (.inl ⟨op,hit⟩))))
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [h.addr]
    intro n hn
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j n (by omega)))).trans (r.placed.image j n hn)
  · intro j
    rw [h.addr]
    exact (canExec_cells_eq _ _ _ _ (cells j)).trans (r.placed.exec j)
  · intro j
    rw [h.addr];exact r.placed.even j
  · intro j
    rw [h.addr];exact r.windows j
  · intro op
    rw [h.pool];exact r.valid op
  · intro op
    rw [h.pool];exact r.aligned op
  · intro op p hit
    rw [h.pool] at hit
    exact (h.active.grants p (.inl (.inr (.inl (.inl (.inr (.inr (.inl ⟨op,hit⟩)))))))).2
      (by have z := r.readable op p hit;rw [child_mem] at z;exact z)
  · intro op
    rw [h.pool,words_of_same_cells _ (r.valid op) (by cases op <;> exact of_decide_eq_true rfl) (pool op)]
    exact r.modulus op
  · rw [h.pool,word_of_same_cells _ (r.valid .mul) 48 (of_decide_eq_true rfl) (pool .mul)]
    exact r.inverse

end Crypto.BlsEthAggregatePubkeys.RISCV64
