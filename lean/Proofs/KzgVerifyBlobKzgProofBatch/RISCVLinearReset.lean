import Proofs.KzgVerifyBlobKzgProofBatch.Weighted
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Weights (phase After)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.Poly1305.RISCV64 (Op execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.RISCV64 (Instruction)

def reset (second : Bool) : List Op :=
  (if second then [lift (.lui 5 524288),add 5 5 32,ins (.add 18 21 5)] else []) ++ [li 24 0]

def atReset (p : Bool) : Nat := if p then 818 else 734
def atLoop (p : Bool) : Nat := if p then 832 else 736
def resume (p : Bool) (s : CPU) := execute (reset p) s
def resetLog (p : Bool) (s : CPU) : Events := observations ((reset p).map core) s

theorem linked (p : Bool) {q : Placement} (profile : q ∈ riscvShaCalls) :
    Placed.checkFragment q (atReset p) ((reset p).map core) = true := by
  have all : (riscvShaCalls).all (fun k => Placed.checkFragment k (atReset p) ((reset p).map core)) = true := by
    cases p <;> decide +kernel
  exact List.all_eq_true.mp all _ profile

structure Continue (ctx : Context) (_r : Region) (p : Bool) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  image : Placed.Installed ctx.profile ctx.base s
  grants : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  data : DataGrants ((reset p).map core) s

variable {ctx : Context} {p : Bool} {s t : CPU} {r : Region} {v : Input} {a : Batch}

theorem entry_pc (ctx : Context) (p : Bool) :
    link ctx (phase p) = ctx.base + BitVec.ofNat 64 (atReset p) := by cases p <;> rfl

theorem effect (p : Bool) (s : CPU) :
    let t := resume p s
    t.pc = s.pc + (if p then 14#64 else 2#64) ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  cases p <;> simp (config := {decide := true}) [resume,execute,reset,li,ins,lift,add,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.reg,CPU.advance,BitVec.add_assoc]

theorem Continue.run (h : Continue ctx r p s) (pc : s.pc = link ctx (phase p)) :
    PointArgs.Path ctx.profile ctx.base s (resetLog p s) (resume p s) ∧
    (resume p s).pc = ctx.base + BitVec.ofNat 64 (atLoop p) ∧
    (resume p s).reg 2 = s.reg 2 ∧
    ∀ q, r.Contains q → (resume p s).mem.cells q = s.mem.cells q := by
  rw [entry_pc] at pc
  obtain ⟨last,stack,memory⟩ := effect p s
  refine ⟨?_,?_,stack,?_⟩
  · have path := Placed.fragment_replay (linked p h.profile) pc h.image h.grants h.data
    rw [Crypto.AES128CTR.RISCV64.run_core] at path
    exact path
  · rw [last,pc,BitVec.add_assoc]
    cases p <;> rfl
  · intro q hit
    rw [memory]

theorem reset_trace (p : Bool) (s t : CPU) (pc : s.pc = t.pc)
    (_stack : s.reg 2 = t.reg 2) : resetLog p s = resetLog p t := by
  cases p <;> simp (config := {decide := true}) [resetLog,reset,observations,ins,lift,add,li,
    Crypto.AES128CTR.RISCV64.Op.accesses,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,pc]

theorem reset_length (p : Bool) (s : CPU) : (resetLog p s).length ≤ 4 := by
  cases p
  · change 1 ≤ 4;decide
  · change 4 ≤ 4;decide

#print axioms linked
#print axioms entry_pc
#print axioms effect
#print axioms Continue.run
#print axioms reset_trace
#print axioms reset_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
