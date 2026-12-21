import Proofs.KzgVerifyCellKzgProofBatch.RISCVDigestGuard
import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebase
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerBranch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestConnect

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (CPU)
open Crypto.Kzg.CellChallenge.RISCV64 (Image)
open Crypto.Kzg.CellChallenge.RISCV64.Qualified (Enough Public)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge.RISCV64.Qualified (EntryContext)

structure Delivery (image : Image) (h : Invocation c l v u p ys ps es s) (outer : BorrowScope) where
  child : Enough image (target c)
  args : child.args = Transcript.args p es
  fields : Public child.toEntry h.entry
  env : EntryContext child outer
  machine : env.source = launch c s

namespace Delivery
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}
    {outer other : BorrowScope}

theorem same (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.reg 2 = t.reg 2) : Public left.child.toEntry right.child.toEntry := by
  have eq := h.same g sp
  exact ⟨left.fields.result.trans (eq.result.trans right.fields.result.symm),
    left.fields.request.trans (eq.request.trans right.fields.request.symm),
    left.fields.scratch.trans (eq.scratch.trans right.fields.scratch.symm),
    left.fields.extent.trans (eq.extent.trans right.fields.extent.symm),
    left.fields.stack.trans (eq.stack.trans right.fields.stack.symm),
    left.fields.link.trans (eq.link.trans right.fields.link.symm),
    left.fields.commitments.trans (eq.commitments.trans right.fields.commitments.symm),
    left.fields.entries.trans (eq.entries.trans right.fields.entries.symm),
    left.fields.table.trans (eq.table.trans right.fields.table.symm),
    left.fields.commitmentIndices.trans (eq.commitmentIndices.trans right.fields.commitmentIndices.symm),
    left.fields.cellIndices.trans (eq.cellIndices.trans right.fields.cellIndices.symm),
    left.fields.cells.trans (eq.cells.trans right.fields.cells.symm),
    left.fields.proofs.trans (eq.proofs.trans right.fields.proofs.symm),
    left.fields.pointers.trans (eq.pointers.trans right.fields.pointers.symm)⟩

def budget (j : Delivery image h outer) := 15 + Crypto.Kzg.CellChallenge.RISCV64.instructionBound j.child.args

structure Segment (j : Delivery image h outer) (xs log : List (List Crypto.RISCV64.Access)) (out : (CPU × Crypto.RISCV64.SailPort.Machine)) : Prop where
  setup : Path c s xs (launch c s)
  state : Crypto.RISCV64.SailPort.StateAgrees out.2 out.1
  bound : log.length ≤ j.budget
  result : Digest.Certified j.env log out.1
  allowed : ∀ e ∈ log, ∀ a ∈ e, CallAccess outer (Crypto.RISCV64.memoryEvent a)

open Crypto.RISCV64.SailPort
open Crypto.Kzg.CellChallenge.RISCV64 (Trace)

theorem serial (j : Delivery image h outer) :
    ∃ out : CPU × Machine, ∃ tail, Trace j.child.body tail ∧ StateAgrees out.2 out.1 ∧
      (j.child.head ++ tail).length ≤ j.budget ∧
      Digest.Certified j.env (j.child.head ++ tail) out.1 ∧
      ∀ e ∈ j.child.head ++ tail, ∀ a ∈ e, CallAccess outer (Crypto.RISCV64.memoryEvent a) := by
  obtain ⟨serial,tail,tr,cert,cost,allowed⟩ := Digest.certify j.env
  obtain ⟨events,eq,ready⟩ := cert.body
  obtain ⟨a,source,_⟩ := Digest.guard j.env j.env.schedule 0 j.env.board j.env.initial (.refl _ _)
  obtain ⟨actual,⟨_,_,_,_,_,_,_,_,⟨_,state,_⟩,_⟩,agreement⟩ := ready.run a source
  exact ⟨(serial,resumeRAM actual.2 serial.mem),tail,tr,Rebase.serialState agreement state,cost,cert,allowed⟩

attribute [local irreducible] launch cpu

theorem paired (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.reg 2 = t.reg 2) :
    ∃ xs log a b, Segment left xs log a ∧ Segment right xs log b ∧ xs.length = 28 := by
  obtain ⟨xs,first,second,count⟩ := h.path.pair g.path sp
  have pub := left.same right sp
  obtain ⟨a,events0,tr0,run0,cost0,res0,allow0⟩ :=
    serial left
  obtain ⟨b,events1,tr1,run1,cost1,res1,allow1⟩ :=
    serial right
  have eq := Crypto.Kzg.CellChallenge.RISCV64.trace_public (Public.enough pub) tr0 tr1
  have head : left.child.head = right.child.head := pub.head
  rw [← eq,← head] at res1 cost1 allow1
  exact ⟨xs,_,a,b,⟨first,run0,cost0,res0,allow0⟩,
    ⟨second,run1,cost1,res1,allow1⟩,count⟩

#print axioms serial
#print axioms same
#print axioms paired
end Delivery
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
