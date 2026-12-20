import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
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

def launch (products : Bool) (p : Placement) (base : Addr) (s : CPU) :=
  Calls.entered p (call products) base (execute (ops products) s)

def log (products : Bool) (s : CPU) :=
  observations ((ops products).map core) s ++ [[Access.fetch (s.pc + BitVec.ofNat 64 (size products)) 4]]

private theorem jump (p : Placement) (c : Call) (base : Addr) (s : CPU) :
    let t := Calls.entered p c base s
    t.pc = target p c base ∧ t.reg 1 = link 4 c base ∧ t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 11 ∧ t.reg 12 = s.reg 12 ∧ t.reg 13 = s.reg 13 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [Calls.entered,CPU.reg,CPU.put]

theorem run (products : Bool) {p : Placement} (base : Addr) (s : CPU)
    (profile : p ∈ riscvShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset products))
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (read : Crypto.AES128CTR.RISCV64.DataGrants ((ops products).map core) s) :
    let t := launch products p base s
    Path p base s (log products s) t ∧
    t.pc = target p (call products) base ∧ t.reg 1 = link 4 (call products) base ∧
    t.reg 10 = arg0 products s ∧ t.reg 11 = arg1 products s ∧
    t.reg 12 = arg2 products s ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  have front := Placed.fragment_replay (linked products profile).1 pc code entry read
  rw [Crypto.AES128CTR.RISCV64.run_core] at front
  obtain ⟨inp,count,output,pos,sp,mem⟩ := effect products s
  let u := execute (ops products) s
  have atCall : u.pc = base + BitVec.ofNat 64 (call products).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    cases products <;> rfl
  obtain ⟨kept,next⟩ := Placed.keeps_code front code entry
  obtain ⟨fetch,grant,ev,step⟩ := Calls.call_replay u profile (linked products profile).2 atCall kept.bytes next
  have last := Path.step fetch grant (.nil _)
  rw [step,ev,show u.pc = s.pc + BitVec.ofNat 64 (size products) from pos] at last
  obtain ⟨dest,ret,a,b,c,_,stack,ram⟩ := jump p (call products) base u
  exact ⟨front.append last,dest,ret,a.trans inp,b.trans count,c.trans output,
    stack.trans sp,ram.trans mem⟩

#print axioms run

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
