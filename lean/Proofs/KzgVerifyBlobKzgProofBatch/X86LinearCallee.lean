import Proofs.KzgG1Lincomb.X86Schedule
import Proofs.KzgVerifyBlobKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Combination
open Crypto.Baseline (Address Region Authority BorrowScope)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)
open Crypto.Kzg.G1Lincomb.X86_64
open Weights (Inputs Output Frame same_scalars)


structure Call (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : Cpu) where
  adx : Bool
  auth : Authority
  args : request s n (37160 + 32*n) = l.request r n
  frame : ∀ q, r.Contains q → auth.writable q → (l.request r n).writable q
  ready : G1Lincomb.X86_64.Ready (⟨s,n,37160 + 32*n,adx,auth⟩ : Context) (s)
  live : Live s
  link : Link (⟨s,n,37160 + 32*n,adx,auth⟩ : Context)
  code : Installed rom (⟨s,n,37160 + 32*n,adx,auth⟩ : Context)

variable {rom : Rom} {l : Linear} {r : Region} {n cap : Nat} {s t u : Cpu} {a : Batch}

noncomputable def Call.child (c : Call rom l r n s) : Context := ⟨s,n,37160 + 32*n,c.adx,c.auth⟩

theorem Call.request_eq (c : Call rom l r n s) : c.child.req = l.request r n := c.args

theorem Call.admission (c : Call rom l r n s) (h : Inputs l r n (byteView s.mem) a) :
    Admission rom c.child := by
  refine ⟨c.ready,?_,c.live,c.link,c.code⟩
  rw [c.request_eq]
  exact h.inputs

theorem Call.same (c : Call rom l r n s) (d : Call rom l r n t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (profile : c.adx = d.adx)
    (one : Inputs l r n (byteView s.mem) a) (two : Inputs l r n (byteView t.mem) a) :
    Public c.child d.child := by
  refine ⟨c.request_eq.trans d.request_eq.symm,?_,pc,profile,?_⟩
  · change layoutAt s = layoutAt t
    rw [layoutAt,layoutAt,stack]
  · rw [c.request_eq]
    exact same_scalars one two

structure Run (c : Call rom l r n s) (a : Batch) (log : Events) (u : Cpu) : Prop where
  path : LocalPath c.child s log u
  returned : Result c.child u
  bound : log.length ≤ instructionBound n
  success : u.regs.get .rax = 0
  value : Output l r (byteView u.mem) a
  frame : Frame l r n (byteView s.mem) (byteView u.mem)

theorem Call.realize (c : Call rom l r n s) (room : Crypto.Kzg.BatchImages.Workspace.Ready r cap n)
    (input : Inputs l r n (byteView s.mem) a) {log : Events}
    (walk : LocalPath c.child c.child.entry log u) (result : Result c.child u)
    (cost : log.length ≤ instructionBound n) : ∃ v, Run c a log v := by
  have path := walk
  have output := result.output
  rw [c.request_eq] at output
  obtain ⟨status,point⟩ := Weights.native_result input output
  refine ⟨u,path,result,cost,status,point,Frame.of_result room ?_⟩
  intro q hit away
  have eq := Walk.keeps_unwritable path q (fun grant => away (c.frame q hit grant))
  change u.mem.read q = s.mem.read q at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Call.pair (c : Call rom l r n s) (d : Call rom l r n t)
    (room : Crypto.Kzg.BatchImages.Workspace.Ready r cap n)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (profile : c.adx = d.adx)
    (one : Inputs l r n (byteView s.mem) a) (two : Inputs l r n (byteView t.mem) a) :
    ∃ log u z, Run c a log u ∧ Run d a log z := by
  have same := c.same d stack pc profile one two
  obtain ⟨u,z,log,left,right,cost,f,g⟩ :=
    local_pair same (c.admission one) (d.admission two)
  obtain ⟨v,p⟩ := c.realize room one left f cost
  obtain ⟨w,q⟩ := d.realize room two right g cost
  exact ⟨log,v,w,p,q⟩

#print axioms Call.request_eq
#print axioms Call.admission
#print axioms Call.same
#print axioms Call.realize
#print axioms Call.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Combination
