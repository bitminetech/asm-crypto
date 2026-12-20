import Proofs.KzgG1Lincomb.RISCVLocal
import Proofs.KzgG1Lincomb.RISCVMap
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay
import Proofs.KzgVerifyBlobKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.G1Lincomb.RISCV64
open Weights (Inputs Output Frame same_scalars)

open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

structure Call (rom : Rom) (l : Linear) (r : Region) (n : Nat) (s : CPU) where
  rights : BorrowScope
  args : request s n (37160 + 32*n) = l.request r n
  frame : ∀ q, r.Contains q → rights.exclusive q → (l.request r n).writable q
  ready : G1Lincomb.RISCV64.Ready (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : Context) (Crypto.BlsFp6Mul.RISCV64.view rights s)
  live : Live s
  link : Link (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : Context)
  code : Installed rom (⟨Crypto.BlsFp6Mul.RISCV64.view rights s,n,37160 + 32*n⟩ : Context)

variable {rom : Rom} {l : Linear} {r : Region} {n cap : Nat} {s t u : CPU} {a : Batch}

noncomputable def Call.child (c : Call rom l r n s) : Context := ⟨Crypto.BlsFp6Mul.RISCV64.view c.rights s,n,37160 + 32*n⟩

theorem Call.request_eq (c : Call rom l r n s) : c.child.req = l.request r n := c.args

theorem Call.admission (c : Call rom l r n s) (h : Inputs l r n s.mem a) :
    Admission rom c.child := by
  refine ⟨c.ready,?_,c.live,c.link,c.code⟩
  rw [c.request_eq]
  exact (Inputs.restrict c.rights h).inputs

theorem Call.same (c : Call rom l r n s) (d : Call rom l r n t)
    (stack : s.reg 2#5 = t.reg 2#5) (pc : s.pc = t.pc)
    (one : Inputs l r n s.mem a) (two : Inputs l r n t.mem a) :
    Public c.child d.child := by
  refine ⟨c.request_eq.trans d.request_eq.symm,?_,pc,?_⟩
  · change layoutAt s = layoutAt t
    rw [layoutAt,layoutAt,stack]
  · rw [c.request_eq]
    exact same_scalars (Inputs.restrict c.rights one) (Inputs.restrict d.rights two)

structure Run (c : Call rom l r n s) (a : Batch) (log : Events) (u : CPU) : Prop where
  path : Crypto.RISCV64.Linked.Replay (images s) s log u
  returned : Result c.child (Crypto.BlsFp6Mul.RISCV64.view c.rights u)
  bound : log.length ≤ instructionBound n
  success : u.reg 10#5 = 0
  value : Output l r u.mem a
  frame : Frame l r n s.mem u.mem
  outside : ∀ q, ¬c.rights.exclusive q → u.mem.cells q = s.mem.cells q

theorem Call.realize (c : Call rom l r n s) (room : Crypto.Kzg.BatchImages.Workspace.Ready r cap n)
    (input : Inputs l r n s.mem a) {log : Events}
    (walk : LocalPath c.child c.child.entry log u) (result : Result c.child u)
    (cost : log.length ≤ instructionBound n) : ∃ v, Run c a log v := by
  have replay := Walk.linked (base := s) walk
  obtain ⟨v,path,eq,outside⟩ := Crypto.BlsG1Mul.Standard.RISCV64.restore_replay
    (scope := c.rights) replay s rfl
  rw [eq] at result
  have output := result.output
  rw [c.request_eq] at output
  obtain ⟨status,point⟩ := Weights.native_result (Inputs.restrict c.rights input) output
  refine ⟨v,path,result,cost,status,Output.restore (scope := c.rights) point,Frame.of_result room ?_,outside⟩
  intro q hit away
  exact outside q (fun grant => away (c.frame q hit grant))

theorem Call.pair (c : Call rom l r n s) (d : Call rom l r n t)
    (room : Crypto.Kzg.BatchImages.Workspace.Ready r cap n)
    (stack : s.reg 2#5 = t.reg 2#5) (pc : s.pc = t.pc)
    (one : Inputs l r n s.mem a) (two : Inputs l r n t.mem a) :
    ∃ log u z, Run c a log u ∧ Run d a log z := by
  have same := c.same d stack pc one two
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Combination
