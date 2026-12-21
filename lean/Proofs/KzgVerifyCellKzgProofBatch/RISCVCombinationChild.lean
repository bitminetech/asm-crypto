import Proofs.KzgG1Lincomb.RISCVLocal
import Proofs.KzgG1Lincomb.RISCVMap
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay
import Proofs.KzgVerifyCellKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination.Child
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.G1Lincomb.RISCV64
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Linear (Header Filled)
open BatchImages.Workspace (slot)
open VerifyBlobKzgProofBatch.Weights (point_view)

structure Call (rom : Rom) (k : Linear) (l : Layout) (v : Input) (a : Values) (z : Header)
    (s : CPU) where
  rights : BorrowScope
  args : request s (Linear.count v.commitments.size a.points.size k) z.size = (z.request k l v a.points.size)
  ready : G1Lincomb.RISCV64.Ready (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,(Linear.count v.commitments.size a.points.size k),z.size⟩ : Context) (Crypto.BlsFp6Mul.RISCV64.view rights s)
  live : Live s
  link : Link (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,(Linear.count v.commitments.size a.points.size k),z.size⟩ : Context)
  code : Installed rom (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,(Linear.count v.commitments.size a.points.size k),z.size⟩ : Context)

variable {rom : Rom} {k : Linear} {l : Layout} {v : Input} {a : Values} {z : Header}
    {s t u : CPU} {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

noncomputable def Call.child (c : Call rom k l v a z s) : Context :=
  ⟨Crypto.BlsFp6Mul.RISCV64.view c.rights s,(Linear.count v.commitments.size a.points.size k),z.size⟩

theorem Call.request_eq (c : Call rom k l v a z s) : c.child.req = (z.request k l v a.points.size) := c.args

theorem Call.admission (c : Call rom k l v a z s) (ok : Values.Valid v cs es ps a)
    (h : Filled k l v a z s.mem) : Admission rom c.child := by
  refine ⟨c.ready,?_,c.live,c.link,c.code⟩
  rw [c.request_eq]
  exact (h.restrict c.rights).inputs ok

theorem Call.same (c : Call rom k l v a z s) (d : Call rom k l v a z t)
    (ok : Values.Valid v cs es ps a)
    (stack : s.reg 2#5 = t.reg 2#5) (pc : s.pc = t.pc)
    (one : Filled k l v a z s.mem) (two : Filled k l v a z t.mem) :
    Public c.child d.child := by
  refine ⟨c.request_eq.trans d.request_eq.symm,?_,pc,?_⟩
  · change layoutAt s = layoutAt t
    rw [layoutAt,layoutAt,stack]
  · rw [c.request_eq]
    exact (one.restrict c.rights).same (two.restrict d.rights) ok

structure Run (c : Call rom k l v a z s) (log : Events) (u : CPU) : Prop where
  path : Crypto.RISCV64.Linked.Replay (images s) s log u
  returned : Result c.child (Crypto.BlsFp6Mul.RISCV64.view c.rights u)
  bound : log.length ≤ instructionBound (Linear.count v.commitments.size a.points.size k)
  success : u.reg 10#5 = 0
  value : G1Fft.HasPoint u.mem (slot (l.scratch v) k.result 144) (a.term v k)
  outside : ∀ q, ¬c.rights.exclusive q → u.mem.cells q = s.mem.cells q

theorem Call.realize (c : Call rom k l v a z s) (ok : Values.Valid v cs es ps a)
    (room : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size)
    (input : Filled k l v a z s.mem) {log : Events}
    (walk : LocalPath c.child c.child.entry log u) (result : Result c.child u)
    (cost : log.length ≤ instructionBound (Linear.count v.commitments.size a.points.size k)) : ∃ f, Run c log f := by
  have replay := Walk.linked (base := s) walk
  obtain ⟨f,path,eq,outside⟩ := Crypto.BlsG1Mul.Standard.RISCV64.restore_replay
    (scope := c.rights) replay s rfl
  rw [eq] at result
  have output := result.output
  rw [c.request_eq] at output
  obtain ⟨status,point⟩ := (input.restrict c.rights).result ok room output
  exact ⟨f,path,result,cost,status,point.move (point_view c.rights f.mem _).symm,outside⟩

theorem Call.pair (c : Call rom k l v a z s) (d : Call rom k l v a z t)
    (ok : Values.Valid v cs es ps a)
    (room : 37160 + 32*Linear.count v.commitments.size a.points.size k ≤ z.size)
    (stack : s.reg 2#5 = t.reg 2#5) (pc : s.pc = t.pc)
    (one : Filled k l v a z s.mem) (two : Filled k l v a z t.mem) :
    ∃ log u f, Run c log u ∧ Run d log f := by
  have same := c.same d ok stack pc one two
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
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Combination.Child
