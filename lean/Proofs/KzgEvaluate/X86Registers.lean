import Proofs.KzgBatchInverse.Zero
import Proofs.KzgEvaluate.X86Calls
import Proofs.KzgEvaluate.X86Capture
import Proofs.KzgEvaluate.Iterations

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Kzg.BatchInverse (Stack slot scaled)
open Crypto.Kzg.Evaluate.Image
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Address)
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure Registers (origin s : Cpu) : Prop where
  stack : s.regs.get .rsp = (layoutAt origin).low
  dest : s.regs.get .rbx = (request origin).result
  point : s.regs.get .r12 = (request origin).z
  poly : s.regs.get .rbp = (request origin).poly
  roots : s.regs.get .r13 = (request origin).work
  factors : s.regs.get .r14 = (request origin).factors.base
  inverse : s.regs.get .r15 = (request origin).reciprocals.base

variable {s t origin : Cpu} {i : Nat} {k : Field}

theorem Initialized.registers (h : Initialized origin s) : Registers origin s := by
  exact ⟨h.stack,h.dest,h.point,h.poly,h.roots,h.factors,h.reciprocals⟩

def Cursor (origin s : Cpu) (i : Nat) (_k : Field) :=
  Registers origin s ∧ index s = BitVec.ofNat 64 i

theorem Cursor.operands (h : Cursor origin s i k) :
    first s k.site = (k.left (request origin) (layoutAt origin) i).base ∧
    second s k.site = (k.right (request origin) (layoutAt origin) i).base ∧
    third s k.site = (k.dest (request origin) (layoutAt origin) i).base := by
  obtain ⟨r,idx⟩ := h
  cases k <;> simp only [Field.site,Field.left,Field.right,Field.dest,first,second,third,
    r.stack,r.point,r.dest,r.poly,r.roots,r.factors,r.inverse,idx,scaled,
    Request.point,Request.dest,Request.input,Request.roots,Request.scratch,
    temp,Stack.product,acc,regionSlice,slot,show BitVec.ofNat 64 (32*0) = 0#64 by rfl,BitVec.add_zero]
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | exact BitVec.add_comm _ _ | rfl

theorem field_parameters (h : Cursor origin s i k) (p : Prepared k.site s t) :
    t.regs.get .rdi = (k.left (request origin) (layoutAt origin) i).base ∧
    t.regs.get .rsi = (k.right (request origin) (layoutAt origin) i).base ∧
    t.regs.get .rdx = (k.dest (request origin) (layoutAt origin) i).base :=
  ⟨p.1.trans h.operands.1,p.2.1.trans h.operands.2.1,p.2.2.1.trans h.operands.2.2⟩

theorem batch_parameters (h : Registers origin s) (base : Address)
    (pc : s.rip = base + BitVec.ofNat 64 (startPC .batch)) (p : Prepared .batch s t) :
    t.regs.get .rdi = (request origin).factors.base ∧
    t.regs.get .rsi = base + BitVec.ofInt 64 x86CountDelta ∧
    t.regs.get .rdx = (request origin).reciprocals.base := by
  refine ⟨p.1.trans h.factors,p.2.1.trans ?_,p.2.2.1.trans ?_⟩
  · rw [second,pc,BitVec.add_assoc]
    rfl
  · exact h.inverse

end Crypto.Kzg.Evaluate.X86_64
