import Proofs.Ed25519PointMul.RISCV64Result

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register view_pc)
set_option maxRecDepth 12000

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (borrow base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrow base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def Scheduled {base : Addr} (c : Call base) (env : c.Environment) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses
    env.schedule 0 env.machine c.cpu events next out ∧ StateAgrees next out ∧ SystemRegistersAgree env.machine next


structure ReferenceResult {base : Addr} (c : Call base) (out : CPU) extends MachineResult c out : Prop where
  sharedCells : ∀ p, shared base c.cpu p → out.mem.cells p = c.cpu.mem.cells p

theorem scheduledResult {base : Addr} (c : Call base) (env : c.Environment)
    {t : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events t) (result : MachineResult c t) :
    ∃ out, Scheduled c env events out ∧ ReferenceResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) := by
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) :=
    path.accesses c.permissions
  obtain ⟨original, restored, viewed, frame⟩ := c.restore path
  obtain ⟨next, out, ran, board, same, machine⟩ :=
    restored.schedule env.schedule 0 c.cpu (BorrowAgreement.refl _ _) env.machine env.board env.initial
  have registers (r : Reg) : out.reg r = t.reg r := by
    rw [viewed, view_register]
    unfold CPU.reg
    rw [same.registers]
  have pc : out.pc = t.pc := by rw [viewed, view_pc, same.pc]
  have bytes : pointAt out (outputRegion c.cpu).base = pointAt t (outputRegion c.cpu).base := by
    rw [viewed, pointAt_view]
    apply pointAt_congr c.outputRAM.noWrap rfl
    intro p home
    exact Crypto.ARM64.Imported.read8_of_cell p (same.memory p (.inr (.inr home))).symm
  have value := result.value
  rw [← bytes] at value
  refine ⟨out, ⟨next, ran, board, machine⟩, ⟨⟨value, pc.trans result.pc,
    (registers _).trans result.stack, (registers _).trans result.status,
    fun i => (registers _).trans (result.saved i), fun r h => (registers _).trans (result.platform r h)⟩, ?_⟩, rights⟩
  intro p held
  have readonly : ¬(borrow base c.cpu).exclusive p :=
    fun h => h.elim (fun stack => c.stackShared p stack held) (fun output => c.outputShared p output held)
  exact (same.memory p (.inl held)).symm.trans (frame p readonly)

theorem actualResult {base : Addr} (c : Call base) (env : c.Environment) :
    ∃ out events, Scheduled c env events out ∧ events.length ≤ instructionBound ∧ ReferenceResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrow base c.cpu) (memoryEvent a) := by
  obtain ⟨_, events, path, bound, result⟩ := serialResult c
  obtain ⟨out, scheduled, reported, rights⟩ := scheduledResult c env path result
  exact ⟨out, events, scheduled, bound, reported, rights⟩

#print axioms actualResult

end Crypto.Ed25519.PointMul.RISCV64
