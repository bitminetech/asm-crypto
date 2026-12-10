import Proofs.BlsG1Uncompress.ARMAmbientPaths
import Proofs.BlsG1Uncompress.ARMEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm)
open Crypto.BlsFpNeg.ARM64 (readWords)

 theorem view_cells_exclusive (sc : BorrowScope) (s : State) (p : Address)
    (exclusive : sc.exclusive p) : (view sc s).mem.cells p = s.mem.cells p := by
  have held : sc.protected p := .inr exclusive
  simp only [view_mem, restrictMem, restrictPerm, if_pos held, exclusive, decide_true, Bool.and_true]
  cases h : s.mem.cells p with
  | none => rfl
  | some c =>
    rcases c with ⟨perm, byte⟩
    cases perm <;> simp

structure AmbientResult {base : Address} (c : AmbientInvocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = status (inputBytes c.cpu)
  returned : out.pc = c.cpu.readReg64 .lr
  abi : ModeledCPUABI c.cpu out
  live : out.status = .Running
  resultPoint : ∀ p, reference (inputBytes c.cpu) = some p → pointBytes c.cpu out = p
  rejected : reference (inputBytes c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

theorem ambient_realize {base : Address} (c : AmbientInvocation base)
    (env : BorrowEnvironment (scope base c.cpu) (fun _ => True))
    {small full : State} {events : List InstructionObservation}
    (smallRun : Crypto.ARM64.Linked.LinkedExecution (imageAt base) (ambientInvocation c).cpu events small)
    (fullRun : Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.cpu events full)
    (seen : small = view (scope base c.cpu) full)
    (result : SerialResult (ambientInvocation c) small)
    (owned : ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e))
    (frame : ∀ p, ¬(scope base c.cpu).exclusive p → full.mem.cells p = c.cpu.mem.cells p) :
    ∃ out, Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ AmbientResult c out := by
  obtain ⟨out, scheduled, cpu, cells⟩ := scheduled_owned fullRun owned env 0 c.cpu rfl (fun _ _ => rfl)
  have smallCPU : CPUProjection small = CPUProjection out := by rw [seen]; exact cpu
  have abi := modeled_abi_of_projection c.cpu (ambientInvocation c).cpu small out rfl smallCPU
    (serial_abi (ambientInvocation c) result (path_platform smallRun))
  have read (reg : Arm64.Reg) : out.readReg64 reg = full.readReg64 reg := by
    simpa only [projection_read64] using (congrArg (fun u : State => u.readReg64 reg) cpu).symm
  have smallPoint : pointBytes (ambientInvocation c).cpu small = pointBytes c.cpu full := by
    rw [seen]
    simp only [pointBytes, ambientInvocation, output, view_reg, view_mem, readWords_view]
  have point (off : Nat) (fits : off + 48 ≤ 144) :
      readWords out.mem (outputCoordinate c.cpu off).base = readWords full.mem (outputCoordinate c.cpu off).base := by
    apply words_of_same_cells (outputCoordinate c.cpu off)
      (Crypto.HMACSHA256.regionSlice_valid _ off 48 c.outputValid fits) (Nat.le_refl 48)
    intro p held
    exact (cells p (.inr (.inl (Crypto.HMACSHA256.regionSlice_inside _ off 48 c.outputValid fits p held)))).symm
  have samePoint : pointBytes c.cpu out = pointBytes c.cpu full := by
    have x := point 0 (by decide)
    have y := point 48 (by decide)
    have z := point 96 (by decide)
    simp only [outputCoordinate, Crypto.HMACSHA256.regionSlice, BitVec.add_zero] at x y z
    simp only [pointBytes, x, y, z]
  refine ⟨out, scheduled, ⟨?_, ?_, abi, ?_, ?_, ?_, ?_⟩⟩
  · have statusFull : full.readReg64 .x0 = status (inputBytes c.cpu) := by
      simpa only [ambientInvocation, inputBytes_view, seen, view_reg] using result.status
    exact (read .x0).trans statusFull
  · have returnFull : full.pc = c.cpu.readReg64 .lr := by
      simpa only [ambientInvocation, seen, Crypto.BlsFp12Mul.ARM64.view_pc, view_reg] using result.returned
    exact (congrArg State.pc cpu).symm.trans returnFull
  · have liveFull : full.status = .Running := by
      simpa only [seen, Crypto.BlsFp12Mul.ARM64.view_live] using result.live
    exact (congrArg State.status cpu).symm.trans liveFull
  · intro p expected
    apply samePoint.trans
    apply smallPoint.symm.trans
    apply result.resultPoint p
    simpa only [ambientInvocation, inputBytes_view] using expected
  · intro rejection p hit
    have old := result.rejected (by simpa only [ambientInvocation, inputBytes_view] using rejection) p (by simpa only [ambientInvocation, output, view_reg] using hit)
    have outExclusive : (scope base c.cpu).exclusive p := .inl hit
    change small.mem.cells p = (view (scope base c.cpu) c.cpu).mem.cells p at old
    rw [seen, view_cells_exclusive _ _ _ outExclusive,
      view_cells_exclusive _ _ _ outExclusive] at old
    exact (cells p (.inr outExclusive)).symm.trans old
  · intro p held awayFrame awayOutput
    exact (cells p held).symm.trans (frame p (fun hit => hit.elim awayOutput awayFrame))

end Crypto.BlsG1Uncompress.ARM64
