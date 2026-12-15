import Proofs.BlsEthAggregatePubkeys.RISCVAddImage

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU MemorySchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.BlsKeyValidatePoint.RISCV64 (code_across_cells subgroup_static_independent)
open Crypto.BlsKeyValidate.RISCV64 (parser_static subgroup_static)
open Crypto.BlsAggregateKeys.RISCV64 (pointPlacement pointBase)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 21000
set_option maxHeartbeats 5000000

variable {s : Session} {t : Position}

theorem Arrived.resources (h : Arrived s t) :
    BlsAggregateKeys.RISCV64.Resources t.cpu.pc t.cpu := by
  have r := s.res.aggregate
  have cells j (inside : j < byteLength BlsAggregateKeys.Image.riscvInstructions + 2) :
      t.cpu.mem.cells ((childAt s.cpu).pc + BitVec.ofNat 64 j) =
      (childAt s.cpu).mem.cells ((childAt s.cpu).pc + BitVec.ofNat 64 j) :=
    h.static _ (.inl (.inl (caller_region_contains_offset (BlsAggregateKeys.RISCV64.wrapperArea _)
      r.placement.window.noWrap j inside)))
  have pointCells j (inside : j < byteLength BlsKeyValidatePoint.Image.riscvInstructions + 2) :
      t.cpu.mem.cells (pointBase (childAt s.cpu).pc + BitVec.ofNat 64 j) =
      (childAt s.cpu).mem.cells (pointBase (childAt s.cpu).pc + BitVec.ofNat 64 j) :=
    h.static _ (.inr (.inl (caller_region_contains_offset
      (BlsKeyValidatePoint.RISCV64.wrapperArea _) r.pointPlace.window.noWrap j inside)))
  let fixed : MemorySchedule (fun _ => True) := ⟨fun _ c => c.mem, fun _ _ _ _ => rfl⟩
  have img := code_across_cells (env := fixed) r.wrapper r.placement (fun _ _ => trivial) cells
  have point := code_across_cells (env := fixed) r.point r.pointPlace (fun _ _ => trivial) pointCells
  have geom : (pointPlacement t.cpu).reg 2#5 = (pointPlacement (childAt s.cpu)).reg 2#5 := by
    simp [pointPlacement,Crypto.RISCV64.reg_put,h.sp]
  have lo p (hit : (BlsAggregateKeys.RISCV64.fullStack t.cpu).Contains p) := h.exclusive p (.inl hit)
  refine {
    pc := rfl
    room := by rw [h.sp];exact r.room
    stackAlign := by rw [h.sp];exact r.stackAlign
    placed := ?_,one := ?_,pool := ?_,loaded := ?_
    readInput := ?_
    readStack := fun p hit => (h.active.grants p (.inr (.inl (lo p hit)))).2 (s.res.readStack p (lo p hit))
    writeStack := fun p hit => (h.active.grants p (.inr (.inl (lo p hit)))).1.trans (s.res.writeStack p (lo p hit))
    writeOutput := fun p hit => (h.active.grants p (.inr (.inl (h.exclusive p (.inr hit))))).1.trans
      (s.res.writeStack p (h.exclusive p (.inr hit)))
    wrapper := by rw [h.pos];exact img.image
    wrapperSuffix := ?_
    placement := by rw [h.pos];exact img.place
    aligned := by rw [h.pos];exact r.aligned
    point := by rw [h.pos];exact point.image
    pointSuffix := ?_
    pointPlace := by rw [h.pos];exact point.place
    parser := ?_, subgroup := ?_
    separated := fun p own share => s.res.separated p (.inl (h.exclusive p own)) (h.shared p share)
    ram := fun p hit => s.res.ram p (h.protected p hit)
    link := by rw [h.link];have := s.res.aligned;bv_omega }
  · unfold BlsAggregateKeys.RISCV64.Placed
    rw [h.shape,h.dest,h.pos,BlsAggregateKeys.RISCV64.layoutAt,h.sp]
    exact r.placed
  · rw [h.pos]
    unfold BlsAggregateKeys.literal Crypto.BlsFp2Mul.fieldValue
    rw [words_of_same_cells _ r.placed.pool (by change 48 ≤ 48;decide)
      (fun p hit => h.static p (.inl (.inr (.inr (.inr hit)))))]
    exact r.one
  · rw [h.pos]
    intro p hit
    exact (h.active.grants p (.inl (.inr (.inl (.inl (.inr (.inr (.inr hit)))))))).2 (by have z := r.pool p hit;rw [child_mem] at z;exact z)
  · constructor
    · rintro ⟨⟩ j hj
      change j < byteLength BlsAggregateKeys.Image.riscvInstructions at hj
      simp only [BlsAggregateKeys.RISCV64.imagesAt,h.pos]
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)))).trans (r.loaded.bytes .main j hj)
    · rintro ⟨⟩ j hj
      change j < byteLength BlsAggregateKeys.Image.riscvInstructions at hj
      have same := cells j (by omega)
      simpa only [BlsAggregateKeys.RISCV64.imagesAt,h.pos,Arm64.Memory.perm,same] using r.loaded.readOnly .main j hj
  · intro p hit
    exact (h.active.grants p (.inl (.inr (.inr (h.headerEq ▸ hit))))).2
      (by have z := r.readInput p (h.shape ▸ hit);rw [child_mem] at z;exact z)
  · intro j hj
    rw [h.pos]
    have bound : j < 2 := hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells _ (by omega)))).trans (r.wrapperSuffix j hj)
  · intro j hj
    rw [h.pos]
    have bound : j < 2 := hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (pointCells _ (by omega)))).trans (r.pointSuffix j hj)
  · rw [h.pos]
    exact parser_static r.parser (fun p hit => h.static p (.inr (.inr (.inl hit))))
  · rw [h.pos]
    exact subgroup_static r.subgroup geom (fun p hit =>
      h.static p (.inr (.inr (.inr (.inl ((subgroup_static_independent _ _ _ p).mp hit))))))

end Crypto.BlsEthAggregatePubkeys.RISCV64
