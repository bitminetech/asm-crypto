import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open VerifyBlobKzgProofBatch.ARM64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.ARM64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : State} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

attribute [local irreducible] args tested launch

structure Site (c : Context) (l : Layout) (v : Input) (u : State) (p : Prefix)
    (x : Fr) (i : Nat) (s : State) : Prop where
  visit : Visit c l v (stack u) p x i s
  access : MulAccess (l.scratch v) (target c) (launch c s)

def Site.child (h : Site c l v u p x i s) : Invocation (Powers.target c) :=
  h.visit.invoke h.access

theorem Site.machine (h : Site c l v u p x i s) : h.child.cpu = launch c s := rfl

def result (c : Context) (s : State) := out (launch c s)

theorem Site.paired (h : Site c l v u p x i s) {w : State} (g : Site c l v w p x i t)
    (sp : (stack u).body = (stack w).body) :
    ∃ es, Run h.child es ∧ Run g.child es := by
  obtain ⟨a,b,d,stackA,linkA⟩ := h.visit.fields
  obtain ⟨a',b',d',stackB,linkB⟩ := g.visit.fields
  apply pair
  all_goals rw [h.machine,g.machine]
  · rw [stackA,stackB,sp]
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact d.trans d'.symm
  · exact linkA.trans linkB.symm

theorem Site.operands (h : Site c l v u p x i s) :
    residue h.child.cpu.mem (leftRegion h.child.cpu).base =
        encodeValue (power x v.commitments.size i (Nat.lt_of_succ_lt h.visit.lt)) ∧
    residue h.child.cpu.mem (rightRegion h.child.cpu).base = encodeValue x ∧
    resultRegion h.child.cpu = cell l v (i+1) := by
  obtain ⟨left,right,_⟩ := h.visit.progress.next h.visit.lt
  rw [h.machine,h.visit.regions.1,h.visit.regions.2.1,h.visit.regions.2.2]
  exact ⟨left,right,rfl⟩

theorem Site.written (h : Site c l v u p x i s) :
    residue (result c s).mem (cell l v (i+1)).base =
        encodeValue (power x v.commitments.size (i+1) h.visit.lt) ∧
    ∀ q, ¬(cell l v (i+1)).Contains q →
      (result c s).mem.cells q = (launch c s).mem.cells q := by
  obtain ⟨left,right,dest⟩ := h.operands
  have effect := BatchInverse.ARM64.Multiply.effect h.child _ _ left right
  rw [dest,(h.visit.progress.next h.visit.lt).2.2,h.machine] at effect
  exact ⟨effect.result,fun q away => effect.frame q away⟩

theorem Site.progress (h : Site c l v u p x i s) :
    Progress l v x (i+1+1) (result c s).mem := by
  obtain ⟨value,frame⟩ := h.written
  refine h.visit.progress.step h.visit.bank.room h.visit.lt ?_ value
  exact fun q _ away => frame q away

theorem Site.returned (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    (result c s).pc = c.base + 760#64 ∧
    (result c s).sp = (stack u).body := by
  have ret := ran.returned
  rw [h.machine] at ret
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  exact ret.stack.trans h.visit.fields.2.2.2.1

#print axioms Site.machine
#print axioms Site.paired
#print axioms Site.operands
#print axioms Site.written
#print axioms Site.progress
#print axioms Site.returned
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
