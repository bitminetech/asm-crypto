import Proofs.KzgBatchInverse.Zero
import Proofs.KzgQuotientInDomain.RISCVCalls
import Proofs.KzgQuotientInDomain.RISCVCapture
import Proofs.KzgQuotientInDomain.Iterations

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Kzg.BatchInverse (Stack slot scaled)
open Crypto.Kzg.QuotientInDomain.Image
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure Registers (origin s : CPU) : Prop where
  stack : s.reg 2#5 = (layoutAt origin).low
  dest : s.reg 9#5 = (request origin).result
  point : s.reg 18#5 = (request origin).z
  poly : s.reg 19#5 = (request origin).poly
  value : s.reg 20#5 = (request origin).y
  roots : s.reg 21#5 = (request origin).work
  factors : s.reg 22#5 = (request origin).factors.base
  inverse : s.reg 23#5 = (request origin).reciprocals.base

variable {s t origin : CPU} {i : Nat} {k : Field}

theorem Initialized.registers (h : Initialized origin s) : Registers origin s := by
  refine ⟨h.stack,h.dest,h.point,h.poly,h.value,h.roots,h.factors,h.reciprocals⟩

def Cursor (origin s : CPU) (i : Nat) (k : Field) :=
  Registers origin s ∧ s.reg 24#5 = BitVec.ofNat 64 i ∧
  (k = .scale → s.reg 25#5 = (slot (request origin).roots i).base)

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
    t.reg 10#5 = (k.left (request origin) (layoutAt origin) i).base ∧
    t.reg 11#5 = (k.right (request origin) (layoutAt origin) i).base ∧
    t.reg 12#5 = (k.dest (request origin) (layoutAt origin) i).base :=
  ⟨p.1.trans h.operands.1,p.2.1.trans h.operands.2.1,p.2.2.1.trans h.operands.2.2⟩

theorem batch_parameters (h : Registers origin s) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC .batch)) (p : Prepared .batch s t) :
    t.reg 10#5 = (request origin).factors.base ∧
    t.reg 11#5 = base + BitVec.ofInt 64 riscvCountDelta ∧
    t.reg 12#5 = (request origin).reciprocals.base := by
  refine ⟨p.1.trans h.factors,p.2.1.trans ?_,p.2.2.1.trans h.inverse⟩
  · rw [second,pc,BitVec.add_assoc]
    rfl

end Crypto.Kzg.QuotientInDomain.RISCV64
