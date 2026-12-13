import Proofs.BlsFp6SubStandard.ARMRun

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister writeWords_word writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2SubStandard.ARM64 (returned returned_mem returned_pc returned_sp returned_status)

theorem separate_lanes {r : Region} (valid : r.Valid) (size : r.bytes = 288)
    {a b : Fin 3} (different : a ≠ b) : (lane r a).Disjoint (lane r b) := by
  have ne : a.val ≠ b.val := fun eq => different (Fin.ext eq)
  have bounds (i : Fin 3) : laneOffset i + 96 ≤ r.bytes := by
    rw [size]
    unfold laneOffset
    have := i.isLt
    omega
  have apart : laneOffset a + 96 ≤ laneOffset b ∨ laneOffset b + 96 ≤ laneOffset a := by
    unfold laneOffset
    omega
  rcases apart with before | after
  · exact regionSlices_disjoint r _ _ _ _ valid before (bounds b)
  · intro p seen
    exact regionSlices_disjoint r _ _ _ _ valid after (bounds a) p ⟨seen.2, seen.1⟩

theorem lower_upper {s : State} (valid : (frame s).Valid) : (lowerFrame s).Disjoint (upperFrame s) :=
  regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 96 ≤ 96; decide)

theorem Run.outside_frame {base : Word} {c : Call base} (r : Run c)
    (p : Word) (outside : ¬ (scope base c.cpu).exclusive p) :
    (returned r.high.out).mem.cells p = c.cpu.mem.cells p := by
  have work : ¬ (lowerFrame c.cpu).Contains p := fun held => outside (.inl (lower_member c.stackExtent held))
  have result (i : Fin 3) : ¬ (lane (dst c.cpu) i).Contains p :=
    fun held => outside (.inr (lane_member rfl c.dstExtent held))
  have start : (start base c.cpu).mem.cells p = c.cpu.mem.cells p := by
    change (Crypto.BlsFp2SubStandard.ARM64.savedMemory c.cpu).cells p = _
    unfold Crypto.BlsFp2SubStandard.ARM64.savedMemory
    have beyond := caller_outside_delta _ (upper_valid c.stackExtent) p
      (fun hp => outside (.inl (upper_member c.stackExtent hp)))
    rw [outer_frame] at beyond
    exact writeWords_outside _ _ _ _ _ beyond
  exact (r.high.effect.unchanged p work (result 2)).trans
    ((r.mid.effect.unchanged p work (result 1)).trans ((r.low.effect.unchanged p work (result 0)).trans start))

theorem Run.saved_word {base : Word} {c : Call base} (r : Run c) (i : Fin 6) :
    r.high.out.mem.read64 (r.high.out.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  let loc := c.cpu.sp - 48#64 + BitVec.ofNat 64 (8 * i.val)
  rw [r.high.effect.sp, r.high.ready.sp]
  change r.high.out.mem.read64 loc = _
  have written : (Crypto.BlsFp2SubStandard.ARM64.savedMemory c.cpu).read64 loc =
      c.cpu.readReg64 (savedRegister i.val) :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  apply Eq.trans (read64_eq_of_cells loc ?_) written
  intro j
  have upper : (upperFrame c.cpu).Contains (loc + BitVec.ofNat 64 j.val) := by
    unfold loc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ (upper_valid c.stackExtent) (8 * i.val + j.val)
      (by change _ < 48; have := i.isLt; have := j.isLt; omega)
    rw [show c.cpu.sp - 48#64 = (upperFrame c.cpu).base from (congrArg Region.base (outer_frame c.cpu)).symm]
    exact hit
  have stack : ¬ (lowerFrame c.cpu).Contains (loc + BitVec.ofNat 64 j.val) :=
    fun hp => lower_upper c.stackExtent _ ⟨hp, upper⟩
  have result (k : Fin 3) : ¬ (lane (dst c.cpu) k).Contains (loc + BitVec.ofNat 64 j.val) :=
    fun hp => c.stackDst _ ⟨upper_member c.stackExtent upper, lane_member rfl c.dstExtent hp⟩
  exact (r.high.effect.unchanged _ stack (result 2)).trans
    ((r.mid.effect.unchanged _ stack (result 1)).trans (r.low.effect.unchanged _ stack (result 0)))

private theorem lane_stable {base : Word} {c : Call base} {i s t} (e : ChildEffect c i s t)
    {k : Fin 3} (different : k ≠ i) (hi : Bool) :
    readWords t.mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (dst c.cpu) k) hi).base =
      readWords s.mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (dst c.cpu) k) hi).base := by
  let area := Crypto.BlsFp2SubStandard.ARM64.lane (lane (dst c.cpu) k) hi
  have valid := Crypto.BlsFp2SubStandard.ARM64.lane_valid rfl (lane_valid rfl c.dstExtent k) hi
  apply Crypto.BlsFp2Add.ARM64.words_from_read
  intro j
  have index :
      s.mem.read64 (area.base + BitVec.ofNat 64 (8 * j.val)) =
        Crypto.BlsFpNeg.ARM64.nthWord (readWords s.mem area.base) j.val := by
    fin_cases j <;> simp [readWords, Crypto.BlsFpNeg.ARM64.nthWord]
  rw [← index]
  apply read64_eq_of_cells
  intro q
  let p := area.base + BitVec.ofNat 64 (8 * j.val) + BitVec.ofNat 64 q.val
  have place : area.Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset area valid _ (by change _ < 48; have := j.isLt; have := q.isLt; omega)
  have within := Crypto.BlsFp2SubStandard.ARM64.lane_member rfl (lane_valid rfl c.dstExtent k) place
  have into := lane_member rfl c.dstExtent within
  exact e.unchanged p (fun h => c.stackDst p ⟨lower_member c.stackExtent h, into⟩)
    (fun h => separate_lanes c.dstExtent rfl different p ⟨within, h⟩)

theorem Run.words {base : Word} {c : Call base} (r : Run c) (i : Fin 3) (hi : Bool) :
    readWords (returned r.high.out).mem (Crypto.BlsFp2SubStandard.ARM64.lane (lane (dst c.cpu) i) hi).base =
      value c.cpu i hi := by
  rw [returned_mem]
  fin_cases i
  · exact (lane_stable r.high.effect (by decide) hi).trans
      ((lane_stable r.mid.effect (by decide) hi).trans (r.low.effect.words hi))
  · exact (lane_stable r.high.effect (by decide) hi).trans (r.mid.effect.words hi)
  · exact r.high.effect.words hi

theorem Run.state {base : Word} {c : Call base} (r : Run c) :
    (returned r.high.out).status = .Running ∧
      (returned r.high.out).pc = c.cpu.readReg64 .lr ∧
      (returned r.high.out).sp = c.cpu.sp ∧
      (returned r.high.out).readReg64 .x0 = 0#64 := by
  have stack := r.high.effect.sp.trans r.high.ready.sp
  refine ⟨(returned_status _).trans r.high.effect.live,
    (returned_pc _).trans (r.saved_word 1),
    (returned_sp _).trans ((congrArg (· + 48#64) stack).trans (BitVec.sub_add_cancel _ _)), ?_⟩
  simpa (config := {decide := true}) [returned, State.readReg64, State.writeReg64, State.setPC,
    RegFile.read, RegFile.write, Reg.x0, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x29, Reg.lr]
    using r.high.effect.status

end Crypto.BlsFp6SubStandard.ARM64
