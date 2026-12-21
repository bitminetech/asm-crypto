import Proofs.BlsPairingCheck.Records
import Proofs.KzgVerifyCellKzgProofBatch.RISCVCallee
import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyResult

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Crypto.BlsMillerLoop (Unchanged)
open Entrance (stack)
variable {base : Address}

/-- All KZG data are public. The trace comparison leaves the initial output,
scratch payload, stack contents, unrelated memory and environment steps independent. -/
structure Public where
  program : Context
  image : Image
  layout : Layout
  arg : Input
  rom : Rom

structure Admission (base : Address) (i : Public) (s : CPU) where
  plan : Validation.Plan i.image i.rom i.program.parent i.program.place i.layout i.arg s
  rights : Rights i.program s
  placement : i.program.place.base = base
  aligned : base.toNat % 2 = 0
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1
  indexes : IndexImage i.arg s
  links : Links i.program
  fit : (⟨base,Crypto.Keccak256.byteLength (Calls.bytes .verify) + 2⟩ : Crypto.Baseline.Region).Valid
  inputs : ∀ j q, (i.layout.source j).Contains q → i.program.parent.shared q
  exclusive : ∀ q, i.program.parent.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (stack s).full.Contains q
  separate : ∀ q, i.program.parent.shared q → ¬ i.program.parent.exclusive q

structure Call (base : Address) where
  info : Public
  cpu : CPU
  entry : Admission base info cpu

structure Call.Environment (c : Call base) extends Ambient c.info.program.parent where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ last, Scheduled c.info.program (Callee c.info.program c.info.image) env.toAmbient 0 env.machine c.cpu log last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last

noncomputable def Call.bound (c : Call base) :=
  Validation.limit c.info.program.place c.info.arg

structure Call.Result (c : Call base) (out : CPU) : Prop where
  post : Validation.Result c.info.layout c.info.arg c.cpu out
  returned : out.pc = c.cpu.reg 1
  gp : out.reg 3 = c.cpu.reg 3
  tp : out.reg 4 = c.cpu.reg 4

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    Placed.Installed .verify base c.cpu := by
  have h := c.entry.plan.resources.screen.loaded
  have image := h.image.1
  rw [c.entry.placement] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩

theorem Admission.publish {i : Public} (a : Admission base i s)
    (h : Validation.Result i.layout i.arg s t)
    (regs : Crypto.RISCV64.BorrowAgreement i.program.parent.protected t u) :
    Validation.Result i.layout i.arg s u := by
  have reg (j : Crypto.RISCV64.Reg) : u.reg j = t.reg j := by simp only [CPU.reg,regs.registers]
  have kept : Unchanged t.mem u.mem i.layout.out := fun q hit =>
    (regs.memory q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))).symm
  have valid := a.plan.resources.screen.entry.space.valid
  have r := h.restored
  refine ⟨⟨(reg _).trans r.top,regs.pc.symm.trans r.ret,fun j => (reg _).trans (r.saved j)⟩,?_⟩
  rw [reg]
  exact ⟨h.answer.code,fun b ok => (Crypto.BlsPairingCheck.keep_word kept valid.out).trans (h.answer.value b ok),
    fun bad => (h.answer.rollback bad).trans kept,fun j q hit =>
      (regs.memory q (.inl (a.inputs j q hit))).symm.trans (h.answer.inputs j q hit),h.answer.capacity⟩

#print axioms Call.code
#print axioms Admission.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
