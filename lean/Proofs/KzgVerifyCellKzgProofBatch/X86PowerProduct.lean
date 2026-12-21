import Proofs.KzgVerifyCellKzgProofBatch.X86PowerAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

attribute [local irreducible] args tested launch

structure Site (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (i : Nat) (s : Cpu) : Prop where
  visit : Visit c l v (stack u) p x i s
  access : MulAccess (l.scratch v) (target c) c.auth (launch c s)

def Site.child (h : Site c l v u p x i s) : Invocation (Powers.target c) :=
  h.visit.invoke h.access

theorem Site.machine (h : Site c l v u p x i s) : h.child.cpu = launch c s := rfl

def result (c : Context) (s : Cpu) := out (launch c s)

theorem Site.paired (h : Site c l v u p x i s) {w : Cpu} (g : Site c l v w p x i t)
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

theorem Site.operands (h : Site c l v u p x i s) :
    residue (byteView h.child.cpu.mem) (leftRegion h.child.cpu).base =
        encodeValue (power x v.commitments.size i (Nat.lt_of_succ_lt h.visit.lt)) ∧
    residue (byteView h.child.cpu.mem) (rightRegion h.child.cpu).base = encodeValue x ∧
    resultRegion h.child.cpu = cell l v (i+1) := by
  obtain ⟨left,right,_⟩ := h.visit.progress.next h.visit.lt
  rw [h.machine,h.visit.regions.1,h.visit.regions.2.1,h.visit.regions.2.2]
  exact ⟨left,right,rfl⟩

theorem Site.written (h : Site c l v u p x i s) :
    residue (byteView (result c s).mem) (cell l v (i+1)).base =
        encodeValue (power x v.commitments.size (i+1) h.visit.lt) ∧
    ∀ q, ¬(cell l v (i+1)).Contains q → ¬(scratchRegion (launch c s)).Contains q →
      (byteView (result c s).mem).cells q = (byteView (launch c s).mem).cells q := by
  obtain ⟨left,right,dest⟩ := h.operands
  have effect := BatchInverse.X86_64.Multiply.effect h.child _ _ left right
  rw [dest,(h.visit.progress.next h.visit.lt).2.2,h.machine] at effect
  have frame := BatchInverse.X86_64.Multiply.stack_effect h.child
  rw [h.machine] at frame
  exact ⟨effect.result,fun q away safe => (effect.frame q away).trans (frame q safe)⟩

theorem Site.progress (h : Site c l v u p x i s) :
    Progress l v x (i+1+1) (byteView (result c s).mem) := by
  obtain ⟨value,frame⟩ := h.written
  refine h.visit.progress.step h.visit.bank.room h.visit.lt ?_ value
  exact fun q hit away => frame q away (fun bad => h.visit.frame.2.2.2.1 q ⟨bad,hit⟩)

theorem Site.returned (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    (result c s).rip = c.base + 916#64 ∧
    (result c s).regs.get .rsp = (stack u).body := by
  have ret := ran.returned
  rw [h.machine] at ret
  refine ⟨ret.pc.trans h.visit.fields.2.2.2.2,?_⟩
  rw [result,ret.stack,h.visit.fields.2.2.2.1,BitVec.sub_add_cancel]

#print axioms Site.machine
#print axioms Site.paired
#print axioms Site.operands
#print axioms Site.written
#print axioms Site.progress
#print axioms Site.returned
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
