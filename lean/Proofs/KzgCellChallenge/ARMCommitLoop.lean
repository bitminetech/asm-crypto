import Proofs.KzgCellChallenge.ARMStart
import Proofs.KzgCellChallenge.ARMCommitData

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (Reg State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem writeWords_perm writeWords_canRead)

structure CommitmentLoop {image : Image} {base : Word} (c : Invocation image base)
    (i : Nat) (s : State) : Prop where
  pc : s.pc = base + 128#64
  result : s.readReg64 .x19 = c.cpu.readReg64 .x0
  request : s.readReg64 .x20 = c.request.base
  work : s.readReg64 .x21 = c.cpu.readReg64 .x2
  limit : s.readReg64 .x22 = BitVec.ofNat 64 c.args.commitments.size
  cells : s.readReg64 .x23 = BitVec.ofNat 64 c.args.entries.size
  cursor : s.readReg64 .x24 = commitmentDest c i
  index : s.readReg64 .x25 = BitVec.ofNat 64 i
  stack : s.sp = c.cpu.sp - 96#64
  running : s.status = .Running
  view : SharedView c s
  header : ByteSpan s.mem (c.cpu.readReg64 .x2 + 24#64)
    (header c.args.commitments.size c.args.entries.size)
  rows : ∀ j : Fin c.args.commitments.size, j.val < i →
    ByteSpan s.mem (commitmentDest c j.val) ⟨c.args.commitments[j].toArray⟩

theorem commitments_start {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (start : WorkspaceStart c s) : CommitmentLoop c 0 s := by
  refine ⟨start.pc, start.result, start.request, start.work, start.commitments, start.cells,
    start.cursor, start.index, start.stack, start.running, ⟨?_, start.shared, ?_⟩,
    start.transcriptHeader, ?_⟩
  · intro p
    rw [start.memory, writeWords_perm, writeWords_perm]
    change (frameMem c.cpu 96#64).perm p = _
    unfold frameMem
    rw [writeWords_perm]
  · intro p n allowed
    rw [start.memory]
    exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ allowed))
  · intro j none
    omega

def commitmentTurn (s : State) : State :=
  runDecoded commitmentBody (runDecoded (test .commitments) s)

private theorem prior_span {image : Image} {base : Word} {c : Invocation image base}
    {s t : State} (i off : Nat) {data : ByteArray} (before : off + data.size ≤ 72 + 48 * i)
    (within : i < c.args.commitments.size)
    (frame : ∀ p, ¬(commitmentSlice c i).Contains p → t.mem.cells p = s.mem.cells p)
    (bytes : ByteSpan s.mem (c.cpu.readReg64 .x2 + BitVec.ofNat 64 off) data) :
    ByteSpan t.mem (c.cpu.readReg64 .x2 + BitVec.ofNat 64 off) data := by
  let work := c.args.work (c.cpu.readReg64 .x2)
  have wm : work ∈ exclusive c.args (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (ARM64.frame c.cpu) := by
    simp [work, exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ wm)
  have fits : 72 + 48 * i + 48 ≤ work.bytes := by
    change _ ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  have ordered := regionSlices_disjoint work off data.size (72 + 48 * i) 48 valid before fits
  have sliceValid := regionSlice_valid work off data.size valid (by omega)
  intro j
  have inside := caller_region_contains_offset _ sliceValid j.val j.isLt
  have stable := read8_of_cell _ (frame _ (fun hit => ordered _ ⟨inside, hit⟩))
  exact stable.trans (bytes j)

set_option maxRecDepth 8192 in
theorem commitments_step {image : Image} {base : Word} {c : Invocation image base}
    {i : Nat} {s : State} (loop : CommitmentLoop c i s) (within : i < c.args.commitments.size) :
    CommitmentLoop c (i + 1) (commitmentTurn s) := by
  let guard := runDecoded (test .commitments) s
  have checked := loop_test .commitments s
  change guard.pc = _ ∧ guard.mem = s.mem ∧ guard.regs = s.regs ∧ guard.sp = s.sp ∧ guard.status = s.status at checked
  have keep (r : Reg) : guard.readReg64 r = s.readReg64 r := by
    simp only [Arm64.State.readReg64, checked.2.2.1, checked.2.2.2.1]
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mFit : c.args.commitments.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  have falls : guard.pc = base + 136#64 := by
    rw [checked.1]
    simp only [Loop.limit, loop.index, loop.limit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mFit,
      Nat.mod_eq_of_lt iFit, if_neg (by omega : ¬c.args.commitments.size ≤ i), loop.pc]
    bv_omega
  have view : SharedView c guard := ⟨fun p => by rw [checked.2.1]; exact loop.view.permissions p,
    fun p hp => by rw [checked.2.1]; exact loop.view.cells p hp,
    fun p n allowed => by rw [checked.2.1]; exact loop.view.readable p n allowed⟩
  let j : Fin c.args.commitments.size := ⟨i, within⟩
  have dest := (keep .x24).trans loop.cursor
  obtain ⟨rights, src⟩ := commitment_ready view ((keep .x20).trans loop.request) j ((keep .x25).trans loop.index) dest
  have effect := commitment_effect guard rights
  obtain ⟨after, row, stable⟩ := commitment_written view effect j src dest
  have fixed (r : Reg) (a : r ≠ .x9) (b : r ≠ .x10) (d : r ≠ .x11) (e : r ≠ .x24) (f : r ≠ .x25) :=
    (effect.preserved r a b d e f).trans (keep r)
  change CommitmentLoop c (i + 1) (runDecoded commitmentBody guard)
  refine ⟨?_, (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.result,
    (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.request,
    (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
    (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.limit,
    (fixed _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.cells,
    ?_, ?_, effect.stack.trans (checked.2.2.2.1.trans loop.stack),
    effect.live.trans (checked.2.2.2.2.trans loop.running), after, ?_, ?_⟩
  · rw [effect.pc, falls]
    bv_omega
  · rw [effect.cursor, dest, commitmentDest, commitmentDest, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [effect.index, keep, loop.index]
    exact (BitVec.ofNat_add (n := 64) i 1).symm
  · apply prior_span i 24 (by rw [header_size]; omega) within stable
    rw [checked.2.1]
    exact loop.header
  · intro k prev
    by_cases atEnd : k.val = i
    · have same : k = j := Fin.eq_of_val_eq atEnd
      subst k
      exact row
    · apply prior_span i (72 + 48 * k.val) (by simp only [ByteArray.size, Vector.size_toArray]; omega) within stable
      rw [checked.2.1]
      exact loop.rows k (by omega)

def commitmentTurns (passes : Nat) (s : State) : State :=
  match passes with
  | 0 => s
  | n + 1 => commitmentTurn (commitmentTurns n s)

theorem commitments_prefix {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (start : WorkspaceStart c s) (passes : Nat) (within : passes ≤ c.args.commitments.size) :
    CommitmentLoop c passes (commitmentTurns passes s) := by
  induction passes with
  | zero => exact commitments_start start
  | succ n ih => exact commitments_step (ih (by omega)) (by omega)

theorem commitments_exit {image : Image} {base : Word} {c : Invocation image base}
    {s : State} (done : CommitmentLoop c c.args.commitments.size s) :
    let out := runDecoded (test .commitments) s
    out.pc = base + 180#64 ∧ out.mem = s.mem ∧ out.regs = s.regs ∧
      out.sp = s.sp ∧ out.status = s.status := by
  have result := loop_test .commitments s
  refine ⟨?_, result.2⟩
  rw [result.1]
  simp only [Loop.limit, done.limit, done.index, le_refl, if_true,
    Loop.stopOffset, Loop.testOffset, done.pc]
  bv_omega

end Crypto.Kzg.CellChallenge.ARM64
