import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearState

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

def launch (l : Linear) (p : Placement) (base : Addr) (s : CPU) :=
  Calls.entered p (call l) base (execute (ops l) s)

def log (l : Linear) (s : CPU) :=
  observations ((ops l).map core) s ++ [[Access.fetch (s.pc + 50#64) 4]]


open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.RISCV64 (request)

theorem request_entered (s : CPU) (l : Linear) (p : Placement) (base : Addr) (n : Nat) :
    request (Calls.entered p (call l) base s) n (37160 + 32*n) = request s n (37160 + 32*n) := by
  simp (config := {decide := true}) [request,Calls.entered,CPU.put,CPU.reg]

theorem Layout.launch_args {l : Linear} {r : Region} {n : Nat} {s : CPU} (h : Layout l r n s)
    (p : Placement) (base : Addr) :
    request (launch l p base s) n (37160 + 32*n) = l.request r n :=
  (request_entered (execute (ops l) s) l p base n).trans (h.args)

theorem jump (s : CPU) (p : Placement) (base : Addr) (l : Linear) :
    let t := Calls.entered p (call l) base s
    t.pc = target p (call l) base ∧ t.reg 1 = link 4 (call l) base ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [Calls.entered,CPU.put,CPU.reg]

#print axioms jump

theorem run (l : Linear) {p : Placement} (base : Addr) (s : CPU)
    (profile : p ∈ riscvShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset l))
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (read : Crypto.AES128CTR.RISCV64.DataGrants ((ops l).map core) s) :
    let t := launch l p base s
    Path p base s (log l s) t ∧
    t.pc = target p (call l) base ∧ t.reg 1 = link 4 (call l) base ∧
    t.reg 2 = s.reg 2 ∧ t.mem = written s := by
  have front := Placed.fragment_replay (linked l profile).1 pc code entry read
  rw [Crypto.AES128CTR.RISCV64.run_core] at front
  obtain ⟨_,_,_,_,_,pos,sp,mem⟩ := effect l s
  let u := execute (ops l) s
  have atCall : u.pc = base + BitVec.ofNat 64 (call l).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    cases l <;> rfl
  obtain ⟨kept,next⟩ := Placed.keeps_code front code entry
  obtain ⟨fetch,grant,ev,step⟩ := Calls.call_replay u profile (linked l profile).2 atCall kept.bytes next
  have last := Path.step fetch grant (.nil _)
  rw [step,ev,show u.pc = s.pc + 50#64 from pos] at last
  obtain ⟨place,link,k,m⟩ := jump u p base l
  exact ⟨front.append last,place,link,k.trans sp,m.trans mem⟩

#print axioms request_entered
#print axioms Layout.launch_args
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearArgs
