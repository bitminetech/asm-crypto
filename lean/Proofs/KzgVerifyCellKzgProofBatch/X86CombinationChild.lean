import Proofs.KzgG1Lincomb.X86Schedule
import Proofs.KzgVerifyCellKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination.Child
open Crypto.Baseline (Address Region Authority BorrowScope)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)
open Crypto.Kzg.G1Lincomb.X86_64
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (Header Filled)
open BatchImages.Workspace (slot)
open VerifyBlobKzgProofBatch.Weights (point_view)

structure Call (rom : Rom) (k : Linear) (l : Layout) (v : Input) (a : Values) (z : Header)
    (s : Cpu) where
  adx : Bool
  auth : Authority
  args : request s (Linear.count v.commitments.size a.points.size k) z.size = (z.request k l v a.points.size)
  ready : G1Lincomb.X86_64.Ready (⟨s,(Linear.count v.commitments.size a.points.size k),z.size,adx,auth⟩ : Context) (s)
  live : Live s
  link : Link (⟨s,(Linear.count v.commitments.size a.points.size k),z.size,adx,auth⟩ : Context)
  code : Installed rom (⟨s,(Linear.count v.commitments.size a.points.size k),z.size,adx,auth⟩ : Context)

variable {rom : Rom} {k : Linear} {l : Layout} {v : Input} {a : Values} {z : Header}
    {s t u : Cpu} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

noncomputable def Call.child (c : Call rom k l v a z s) : Context :=
  ⟨s,(Linear.count v.commitments.size a.points.size k),z.size,c.adx,c.auth⟩

theorem Call.request_eq (c : Call rom k l v a z s) : c.child.req = (z.request k l v a.points.size) := c.args

theorem Call.admission (c : Call rom k l v a z s) (ok : Values.Valid v cs es ps a)
    (h : Filled k l v a z (byteView s.mem)) : Admission rom c.child := by
  refine ⟨c.ready,?_,c.live,c.link,c.code⟩
  rw [c.request_eq]
  exact h.inputs ok

theorem Call.same (c : Call rom k l v a z s) (d : Call rom k l v a z t)
    (ok : Values.Valid v cs es ps a)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (profile : c.adx = d.adx)
    (one : Filled k l v a z (byteView s.mem)) (two : Filled k l v a z (byteView t.mem)) :
    Public c.child d.child := by
  refine ⟨c.request_eq.trans d.request_eq.symm,?_,pc,profile,?_⟩
  · change layoutAt s = layoutAt t
    rw [layoutAt,layoutAt,stack]
  · rw [c.request_eq]
    exact one.same two ok

structure Run (c : Call rom k l v a z s) (log : Events) (u : Cpu) : Prop where
  path : LocalPath c.child s log u
  returned : Result c.child u
  bound : log.length ≤ instructionBound (Linear.count v.commitments.size a.points.size k)
  success : u.regs.get .rax = 0
  value : G1Fft.HasPoint (byteView u.mem) (slot (l.scratch v) k.result 144) (a.term v k)
  outside : ∀ q, ¬c.auth.writable q → (byteView u.mem).cells q = (byteView s.mem).cells q

theorem Call.realize (c : Call rom k l v a z s) (ok : Values.Valid v cs es ps a)
    (room : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size)
    (input : Filled k l v a z (byteView s.mem)) {log : Events}
    (walk : LocalPath c.child c.child.entry log u) (result : Result c.child u)
    (cost : log.length ≤ instructionBound (Linear.count v.commitments.size a.points.size k)) : ∃ f, Run c log f := by
  have output := result.output
  rw [c.request_eq] at output
  obtain ⟨status,point⟩ := input.result ok room output
  refine ⟨u,walk,result,cost,status,point,?_⟩
  intro q away
  have eq := Walk.keeps_unwritable walk q away
  change u.mem.read q = s.mem.read q at eq
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Call.pair (c : Call rom k l v a z s) (d : Call rom k l v a z t)
    (ok : Values.Valid v cs es ps a)
    (room : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (pc : s.rip = t.rip) (profile : c.adx = d.adx)
    (one : Filled k l v a z (byteView s.mem)) (two : Filled k l v a z (byteView t.mem)) :
    ∃ log u f, Run c log u ∧ Run d log f := by
  have same := c.same d ok stack pc profile one two
  obtain ⟨u,w,log,left,right,cost,f,g⟩ :=
    local_pair same (c.admission ok one) (d.admission ok two)
  obtain ⟨m,p⟩ := c.realize ok room one left f cost
  obtain ⟨n,q⟩ := d.realize ok room two right g cost
  exact ⟨log,m,n,p,q⟩

#print axioms Call.request_eq
#print axioms Call.admission
#print axioms Call.same
#print axioms Call.realize
#print axioms Call.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination.Child
