import Proofs.KzgVerifyCellKzgProofBatch.ARMFPCR
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsPairingCheck.Records

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native

open Arm64 (State)
open Crypto.Baseline (BorrowScope Address Region CallAccess)
open Crypto.ARM64.Imported
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.BlsMillerLoop (Unchanged)
open Entrance (stack)
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {base : Address} {s t u : State} {e : Log}

/-- All KZG data are public. The trace comparison leaves the initial output,
scratch payload, stack contents, unrelated memory and environment steps independent. -/
structure Public where
  program : Context
  image : Image
  layout : Layout
  arg : Input
  rom : Rom

structure Admission (base : Address) (i : Public) (s : State) where
  plan : Validation.Plan i.image i.rom i.program.parent i.program.place i.layout i.arg s
  rights : Rights i.program s
  placement : i.program.place.base = base
  aligned : base.toNat % 4 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  inputs : ∀ j q, (i.layout.source j).Contains q → i.program.parent.shared q
  exclusive : ∀ q, i.program.parent.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (stack s).full.Contains q
  separate : ∀ q, i.program.parent.shared q → ¬ i.program.parent.exclusive q

structure Call (base : Address) where
  info : Public
  cpu : State
  fpcr : BitVec 32
  entry : Admission base info cpu

abbrev Call.Environment (c : Call base) := BorrowEnvironment c.info.program.parent (fun _ => True)

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Machine) : Prop :=
  Scheduled c.info.program (Callee c.info.program c.info.image) env 0 ⟨c.cpu,c.fpcr⟩ log out

noncomputable def Call.bound (c : Call base) :=
  Validation.limit c.info.image c.info.program.place c.info.layout c.info.arg c.cpu

structure Call.Result (c : Call base) (out : Machine) : Prop where
  post : Validation.Result c.info.layout c.info.arg c.cpu out.cpu
  fpcr : out.fpcr = c.fpcr
  x18 : out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu
  fpsr : out.cpu.fpsr = c.cpu.fpsr
  threadPointer : out.cpu.tpidrEl0 = c.cpu.tpidrEl0

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    (Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.program .verify base).CodeLoaded c.cpu.mem := by
  have h := c.entry.plan.resources.screen.loaded
  have image := h.image
  unfold Entrance.Blocks.Installed at image
  rw [c.entry.placement] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩

theorem Admission.publish {i : Public} (a : Admission base i s)
    (h : Validation.Result i.layout i.arg s t)
    (regs : CPUProjection t = CPUProjection u)
    (same : SameCellsOn i.program.parent.protected t.mem u.mem) :
    Validation.Result i.layout i.arg s u := by
  have reg (j : Arm64.Reg) : u.readReg64 j = t.readReg64 j := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 j) regs).symm
  have kept : Unchanged t.mem u.mem i.layout.out := fun q hit =>
    (same q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))).symm
  have valid := a.plan.resources.screen.entry.space.valid
  have r := h.restored
  refine ⟨⟨(congrArg State.sp regs).symm.trans r.top,(congrArg State.pc regs).symm.trans r.ret,
    (congrArg State.status regs).symm.trans r.live,fun j => (reg _).trans (r.saved j)⟩,?_⟩
  rw [reg]
  exact ⟨h.answer.code,fun b ok => (Crypto.BlsPairingCheck.keep_word kept valid.out).trans (h.answer.value b ok),
    fun bad => (h.answer.rollback bad).trans kept,fun j q hit =>
      (same q (.inl (a.inputs j q hit))).symm.trans (h.answer.inputs j q hit),h.answer.capacity⟩

#print axioms Call.code
#print axioms Admission.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
