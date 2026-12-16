import Proofs.KzgBatchInverse.Zero
import Proofs.KzgQuotientInDomain.ARMCalls
import Proofs.KzgQuotientInDomain.ARMCapture
import Proofs.KzgQuotientInDomain.Iterations

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Kzg.BatchInverse (Stack slot scaled)
open Crypto.Kzg.QuotientInDomain.Image
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Address)
open Arm64 (State)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure Registers (origin s : State) : Prop where
  stack : s.sp = (layoutAt origin).low
  dest : s.readReg64 .x19 = (request origin).result
  point : s.readReg64 .x20 = (request origin).z
  poly : s.readReg64 .x21 = (request origin).poly
  value : s.readReg64 .x22 = (request origin).y
  roots : s.readReg64 .x23 = (request origin).work
  factors : s.readReg64 .x24 = (request origin).factors.base
  inverse : s.readReg64 .x25 = (request origin).reciprocals.base

variable {s t origin : State} {i : Nat} {k : Field}

theorem Initialized.registers (h : Initialized origin s) : Registers origin s := by
  refine ⟨h.stack,h.dest,h.point,h.poly,h.value,h.roots,h.factors,h.reciprocals⟩

def Cursor (origin s : State) (i : Nat) (k : Field) :=
  Registers origin s ∧ s.readReg64 .x26 = BitVec.ofNat 64 i ∧
  (k = .scale → s.readReg64 .x27 = (slot (request origin).roots i).base)

theorem Cursor.operands (h : Cursor origin s i k) :
    first s k.site = (k.left (request origin) (layoutAt origin) i).base ∧
    second s k.site = (k.right (request origin) (layoutAt origin) i).base ∧
    third s k.site = (k.dest (request origin) (layoutAt origin) i).base := by
  obtain ⟨r,idx,hold⟩ := h
  cases k <;> try simp only [hold rfl]
  all_goals simp only [Field.site,Field.left,Field.right,Field.dest,first,second,third,
    r.stack,r.point,r.value,r.dest,r.poly,r.roots,r.factors,r.inverse,idx,scaled,
    Request.point,Request.value,Request.dest,Request.input,Request.roots,Request.scratch,
    temp,Stack.product,acc,regionSlice,slot,BitVec.add_zero]
  all_goals try rw [hold rfl]
  all_goals try simp only [slot,Request.roots,Request.scratch,regionSlice,BitVec.add_zero,true_and,and_true]
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl

theorem field_parameters (h : Cursor origin s i k) (p : Prepared k.site s t) :
    t.readReg64 .x0 = (k.left (request origin) (layoutAt origin) i).base ∧
    t.readReg64 .x1 = (k.right (request origin) (layoutAt origin) i).base ∧
    t.readReg64 .x2 = (k.dest (request origin) (layoutAt origin) i).base :=
  ⟨p.1.trans h.operands.1,p.2.1.trans h.operands.2.1,p.2.2.1.trans h.operands.2.2⟩

theorem batch_parameters (h : Registers origin s) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC .batch)) (p : Prepared .batch s t) :
    t.readReg64 .x0 = (request origin).factors.base ∧
    t.readReg64 .x1 = base + BitVec.ofInt 64 arm64CountDelta ∧
    t.readReg64 .x2 = (request origin).reciprocals.base := by
  refine ⟨p.1.trans h.factors,p.2.1.trans ?_,p.2.2.1.trans h.inverse⟩
  · rw [second,pc,BitVec.add_assoc]
    rfl

end Crypto.Kzg.QuotientInDomain.ARM64
