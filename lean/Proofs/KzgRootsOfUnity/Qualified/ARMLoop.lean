import Proofs.KzgRootsOfUnity.Qualified.ARMLoopInputs

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (Region)
open Crypto.Kzg.FrMul.ARM64 (modulusRegion)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem LoopInputs.after_iteration {base : Word} {s t : State} {order i : Nat}
    (before : LoopInputs base s order i) (more : i < order)
    (step : IterationFacts base s t order i) : LoopInputs base t order (i + 1) := by
  obtain ⟨events, _, path⟩ := step.path
  have outside (p : Word) (notTable : ¬(outputRegion (s.readReg64 .x19) order).Contains p) :
      t.mem.cells p = s.mem.cells p :=
    step.frame p (fun hit => notTable (element_contains before.extent more hit))
  have localAddress : pointRegion t = pointRegion s := by rw [pointRegion, pointRegion, step.sp]
  have tableAddress : outputRegion (t.readReg64 .x19) order = outputRegion (s.readReg64 .x19) order := by
    rw [step.dest]
  have point (p : Word) (hit : (pointRegion s).Contains p) : t.mem.cells p = s.mem.cells p :=
    outside p (fun table => before.pointSeparate p ⟨hit, table⟩)
  let pool := modulusRegion (multiplyBase base)
  have constants (p : Word) (hit : pool.Contains p) : t.mem.cells p = s.mem.cells p :=
    outside p (fun table => before.poolSeparate p ⟨hit, table⟩)
  refine ⟨step.pc, step.orderReg.trans before.publicOrder, step.index, by omega, by omega, before.machineBound,
    step.live, path.keeps_code before.rootCode, path.keeps_code before.multiplyCode,
    tableAddress.symm ▸ before.extent, localAddress.symm ▸ before.pointValid, before.poolValid,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hit
    rw [tableAddress] at hit
    exact readable_after path p 1 (before.tableRead p hit)
  · intro p hit
    rw [tableAddress] at hit
    rw [writable_after path]
    exact before.tableWrite p hit
  · intro p hit
    rw [localAddress] at hit
    exact readable_after path p 1 (before.pointRead p hit)
  · intro p hit
    exact readable_after path p 1 (before.poolRead p hit)
  · rw [localAddress, tableAddress]; exact before.pointSeparate
  · rw [tableAddress]; exact before.poolSeparate
  · rw [localAddress]
    have stable : readLimbs t.mem (pointRegion s).base = readLimbs s.mem (pointRegion s).base :=
      block_read_same _ before.pointValid (by change 32 ≤ 32; decide) point
    rw [stable]
    exact before.pointValue
  · have stable : readLimbs t.mem pool.base = readLimbs s.mem pool.base :=
      block_read_same pool before.poolValid (by change 32 ≤ 40; decide) constants
    change readLimbs t.mem pool.base = _
    rw [stable]
    exact before.modulus
  · have stable : t.mem.read64 (pool.base + 32#64) = s.mem.read64 (pool.base + 32#64) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply constants
      apply caller_region_contains_offset _ before.poolValid
      change 32 + j.val < 40
      have := j.isLt
      omega
    exact stable.trans before.inverse
  · rw [step.dest]; exact step.writtenPrefix

structure LoopResult (base : Word) (s out : State) (order i : Nat) : Prop where
  path : ∃ events, events.length = 227 * (order - i) + 2 ∧ LinkedExecution (imageAt base) s events out
  pc : out.pc = base + 0xd8#64
  stack : out.sp = s.sp
  live : out.status = .Running
  written : Prefix out.mem (s.readReg64 .x19) order order
  frame : ∀ p, ¬(outputRegion (s.readReg64 .x19) order).Contains p → out.mem.cells p = s.mem.cells p

theorem run_loop {base : Word} {order i : Nat} {s : State} (start : LoopInputs base s order i) :
    ∃ out, LoopResult base s out order i := by
  have general (n : Nat) : ∀ {j : Nat} {first : State}, order - j = n → LoopInputs base first order j →
      ∃ out, LoopResult base first out order j := by
    induction n with
    | zero =>
      intro j first left state
      have done : j = order := by have := state.bound; omega
      subst j
      have finalPc := compare_address state.location state.publicOrder state.index state.bound state.machineBound
      have after := compare_effect first
      have trail := compare_path state.location state.rootCode state.live
      refine ⟨afterCompare first, ⟨_, ?_, trail⟩, by simpa using finalPc, ?_, ?_, ?_, ?_⟩
      · simp [Crypto.HMACSHA256.ARM64.decodedEvents_length]
      · rw [after]; rfl
      · rw [after]; exact state.live
      · rw [after]; exact state.written
      · intro p _; rw [after]; rfl
    | succ n ih =>
      intro j first left state
      have next : j < order := by omega
      have code : ∀ tag, tag = Code.roots ∨ tag = Code.multiply → (imageAt base tag).CodeLoaded first.mem := by
        intro tag which
        rcases which with rfl | rfl
        · exact state.rootCode
        · exact state.multiplyCode
      have localStep := iteration state.location state.publicOrder state.index state.nonzero next state.machineBound
        state.live code state.extent state.written state.pointValue (state.operands next)
      have ready := state.after_iteration next localStep
      obtain ⟨out, after⟩ := ih (by omega : order - (j + 1) = n) ready
      obtain ⟨a, aCount, al⟩ := localStep.path
      obtain ⟨b, bCount, bl⟩ := after.path
      refine ⟨out, ⟨a ++ b, ?_, al.append bl⟩, after.pc, after.stack.trans localStep.sp, after.live, ?_, ?_⟩
      · rw [List.length_append, aCount, bCount, left, show order - (j + 1) = n by omega]
        omega
      · simpa only [localStep.dest] using after.written
      · intro p outside
        have afterOutside : ¬(outputRegion ((iterationResult first).readReg64 .x19) order).Contains p := by
          rwa [localStep.dest]
        exact (after.frame p afterOutside).trans (localStep.frame p
          (fun inside => outside (element_contains state.extent next inside)))
  exact general _ rfl start

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
