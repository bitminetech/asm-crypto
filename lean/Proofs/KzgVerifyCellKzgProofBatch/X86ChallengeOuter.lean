import Proofs.KzgVerifyCellKzgProofBatch.X86PowerBranch
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Enough Public)

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge.X86_64 (eventAccess)

structure Delivery (image : Image) (h : Invocation c l v u p ys ps es s) (outer : BorrowScope) where
  child : Enough image (target c)
  args : child.args = Transcript.args p es
  fields : Public child.toEntry h.entry
  machine : child.cpu = launch c s
  wide : Delegated outer child.scope
  env : Crypto.X86_64.Environment outer

namespace Delivery
variable {h : Invocation c l v u p ys ps es s} {g : Invocation c l v w p ys ps es t}
    {outer other : BorrowScope}

theorem same (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : Public left.child.toEntry right.child.toEntry := by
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

def budget (j : Delivery image h outer) := 13 + Crypto.Kzg.CellChallenge.X86_64.stepBound image j.child.args

structure Segment (j : Delivery image h outer) (xs log : List Crypto.X86_64.Event) (out : Cpu) : Prop where
  setup : Path c s xs (launch c s)
  body : j.child.WideExecution j.env log out
  bound : log.length ≤ j.budget
  result : j.child.Result out
  keeps : ∀ q, outer.protected q → ¬j.child.scope.exclusive q →
    out.mem.read q = (launch c s).mem.read q
  allowed : ∀ e ∈ log, CallAccess outer (eventAccess e)

attribute [local irreducible] launch cpu

theorem paired (left : Delivery image h outer) (right : Delivery image g other)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs log a b, Segment left xs log a ∧ Segment right xs log b ∧ xs.length = 19 := by
  obtain ⟨xs,first,second,count⟩ := h.path.pair g.path sp
  have pub := left.same right sp
  obtain ⟨a,events0,tr0,run0,cost0,res0,keep0,allow0⟩ :=
    left.child.execute_wide left.wide left.env
  obtain ⟨b,events1,tr1,run1,cost1,res1,keep1,allow1⟩ :=
    right.child.execute_wide right.wide right.env
  have eq := Crypto.Kzg.CellChallenge.X86_64.trace_public (Public.enough pub) tr0 tr1
  have head : left.child.head = right.child.head := pub.head
  rw [← eq,← head] at run1 cost1 allow1
  rw [left.machine] at keep0
  rw [right.machine] at keep1
  exact ⟨xs,_,a,b,⟨first,run0,cost0,res0,keep0,allow0⟩,
    ⟨second,run1,cost1,res1,keep1,allow1⟩,count⟩

#print axioms same
#print axioms paired
end Delivery
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
