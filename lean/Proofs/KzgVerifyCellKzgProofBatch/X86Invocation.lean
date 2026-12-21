import Proofs.KzgVerifyCellKzgProofBatch.X86BodyFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86JourneyResult

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 9500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (Address BorrowScope Region KeepsBorrowed)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.BlsMillerLoop (Unchanged)
open Entrance (stack)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {base : Address} {s t : Cpu}

structure Public where
  program : Context
  image : Crypto.Kzg.CellChallenge.X86_64.Image
  layout : Layout
  arg : Input
  rom : Rom

structure Admission (base : Address) (i : Public) (s : Cpu) where
  plan : Validation.Plan i.image i.rom i.program.parent i.program.place i.layout i.arg s
  rights : Rights i.program s
  images : Images i.program
  placement : i.program.place.base = base
  feature : i.program.place.adx = FeatureProfile.accelerated
  sha : i.image.accelerated = i.program.place.adx
  direction : s.flags.df = false
  fit : (⟨base,Crypto.Keccak256.byteLength (Calls.bytes i.program.place.adx .verify)⟩ : Region).Valid
  inputs : ∀ j q, (i.layout.source j).Contains q → i.program.parent.shared q
  exclusive : ∀ q, i.program.parent.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (stack s).full.Contains q
  separate : ∀ q, i.program.parent.shared q → ¬ i.program.parent.exclusive q

structure Call (base : Address) where
  info : Public
  cpu : Cpu
  entry : Admission base info cpu

abbrev Call.Environment (c : Call base) := Crypto.X86_64.Environment c.info.program.parent

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Cpu) : Prop :=
  Scheduled c.info.program (Callee c.info.program c.info.image) env 0 c.cpu log out

noncomputable def Call.bound (c : Call base) :=
  Validation.limit c.info.image c.info.program.place c.info.arg

structure Call.Result (c : Call base) (out : Cpu) : Prop where
  post : Validation.Result c.info.layout c.info.arg c.cpu out
  platform : Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

theorem Call.code (c : Call base) : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes FeatureProfile.accelerated .verify) base c.cpu := by
  have h := c.entry.plan.resources.screen.loaded
  have image := h.image
  unfold Entrance.Blocks.Installed at image
  rw [c.entry.placement,c.entry.feature] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩

theorem Admission.publish {i : Public} (a : Admission base i s)
    (h : Validation.Result i.layout i.arg s t)
    (m : Mem) (same : KeepsBorrowed i.program.parent t.mem.read m.read) :
    Validation.Result i.layout i.arg s {t with mem := m} := by
  have cells (q : Address) (hq : i.program.parent.protected q) :
      (byteView m).cells q = (byteView t.mem).cells q := by
    simp only [byteView,Arm64.Memory.ofFn,same q hq]
  have kept : Unchanged (byteView t.mem) (byteView m) i.layout.out :=
    fun q hit => cells q (.inr ((a.exclusive q).mpr (.inr (.inl hit))))
  have valid := a.plan.resources.screen.entry.space.valid
  have r := h.restored
  exact ⟨⟨r.top,r.ret,r.live,r.saved⟩,h.answer.code,
    fun b ok => (Crypto.BlsPairingCheck.keep_word kept valid.out).trans (h.answer.value b ok),
    fun bad => (h.answer.rollback bad).trans kept,fun j q hit =>
      (cells q (.inl (a.inputs j q hit))).trans (h.answer.inputs j q hit),h.answer.capacity⟩

#print axioms Call.code
#print axioms Admission.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
