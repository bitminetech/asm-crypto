import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerBranch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestConnect

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.Kzg.CellChallenge.ARM64.Qualified (Enough Public)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)
open Crypto.Kzg.ComputeCells.ARM64 (Readable)

structure Delivery (image : Image) (h : Invocation c l v u p ys ps es s) (outer : BorrowScope) where
  child : Enough image (target c)
  args : child.args = Transcript.args p es
  fields : Public child.toEntry h.entry
  machine : child.cpu = launch c s
  wide : Delegated outer child.body.scope
  env : BorrowEnvironment outer (fun _ => True)
  fp : BitVec 32

namespace Delivery
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}
    {outer other : BorrowScope}

theorem same (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.sp = t.sp) : Public left.child.toEntry right.child.toEntry := by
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

noncomputable def budget (j : Delivery image h outer) := j.child.bound

structure Segment (j : Delivery image h outer) (xs log : List Crypto.ARM64.Imported.InstructionObservation) (out : State) : Prop where
  setup : Path c s xs (launch c s)
  body : j.child.WideExecution j.env j.fp log ⟨out,j.fp⟩
  bound : log.length ≤ j.budget
  result : j.child.Result out
  keeps : ∀ q, outer.protected q → ¬j.child.body.scope.exclusive q →
    out.mem.cells q = (launch c s).mem.cells q
  readable : ∀ q, outer.protected q → Readable out.mem (launch c s).mem q
  writable : ∀ q, outer.exclusive q → (launch c s).mem.canWrite q 1 = true →
    out.mem.canWrite q 1 = true
  allowed : ∀ e ∈ log, CallAccess outer (observedAccessEvent e)

attribute [local irreducible] launch cpu

theorem paired (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.sp = t.sp) :
    ∃ xs log a b, Segment left xs log a ∧ Segment right xs log b ∧ xs.length = 22 := by
  obtain ⟨xs,first,second,count⟩ := h.path.pair g.path sp
  have pub := left.same right sp
  obtain ⟨a,events0,tr0,run0,cost0,res0,keep0,read0,write0,allow0⟩ :=
    left.child.execute_wide left.wide left.env left.fp
  obtain ⟨b,events1,tr1,run1,cost1,res1,keep1,read1,write1,allow1⟩ :=
    right.child.execute_wide right.wide right.env right.fp
  have eq := Crypto.Kzg.CellChallenge.ARM64.Qualified.trace_public (Public.enough pub) tr0 tr1
  have head : left.child.head = right.child.head := pub.initial left.child.front right.child.front
  rw [← eq,← head] at run1 cost1 allow1
  rw [left.machine] at keep0 read0 write0
  rw [right.machine] at keep1 read1 write1
  exact ⟨xs,_,a,b,⟨first,run0,cost0,res0,keep0,read0,write0,allow0⟩,
    ⟨second,run1,cost1,res1,keep1,read1,write1,allow1⟩,count⟩

#print axioms same
#print axioms paired
end Delivery
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
