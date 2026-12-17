import Proofs.KzgBatchInverse.Zero
import Proofs.KzgProofImpl.RISCVCalls
import Proofs.KzgProofImpl.RISCVCapture
import Proofs.KzgProofImpl.Operands

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Kzg.BatchInverse (Stack slot scaled)
open Crypto.Kzg.ProofImpl.Image
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure Registers (origin s : CPU) : Prop where
  stack : s.reg 2#5 = (layoutAt origin).low
  settings : s.reg 9#5 = (request origin).settings
  poly : s.reg 18#5 = (request origin).poly
  z : s.reg 19#5 = (request origin).z
  work : s.reg 20#5 = (request origin).work
  proof : s.reg 21#5 = (request origin).proof
  y : s.reg 22#5 = (request origin).y

variable {s t origin : CPU} {i : Nat} {k : Field}

theorem Initialized.registers (h : Initialized origin s) : Registers origin s := by
  exact ⟨h.stack,h.settings,h.poly,h.z,h.work,h.proof,h.y⟩

def Cursor (origin s : CPU) (i : Nat) (k : Field) :=
  Registers origin s ∧ s.reg 23#5 = BitVec.ofNat 64 i ∧
    (k ≠ .shift → s.reg 24#5 = BitVec.ofNat 64 (32 * i))

theorem Cursor.operands (h : Cursor origin s i k) :
    first s k.site = (k.left (request origin) (layoutAt origin) i).base ∧
    second s k.site = (k.right (request origin) (layoutAt origin) i).base ∧
    third s k.site = (k.dest (request origin) (layoutAt origin) i).base := by
  obtain ⟨r,idx,extra⟩ := h
  cases k <;> simp only [Field.site,Field.left,Field.right,Field.dest,first,second,third,
    r.z,r.y,r.poly,r.work,idx,scaled,Request.point,Request.value,Request.input,Request.roots,
    Request.shifted,Request.denom,Request.inverses,Request.quotient,Request.scratch,
    regionSlice,slot,BitVec.add_zero]
  all_goals try rw [extra (by decide)]
  all_goals repeat' apply And.intro
  all_goals first | rfl | exact extra rfl | bv_omega

theorem field_parameters (h : Cursor origin s i k) (p : Prepared k.site s t) :
    t.reg 10#5 = (k.left (request origin) (layoutAt origin) i).base ∧
    t.reg 11#5 = (k.right (request origin) (layoutAt origin) i).base ∧
    t.reg 12#5 = (k.dest (request origin) (layoutAt origin) i).base :=
  ⟨p.1.trans h.operands.1,p.2.1.trans h.operands.2.1,p.2.2.1.trans h.operands.2.2⟩

theorem batch_parameters (h : Registers origin s) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC .batch)) (p : Prepared .batch s t) :
    t.reg 10#5 = (request origin).denom.base ∧
    t.reg 11#5 = base + BitVec.ofInt 64 riscvCountDelta ∧
    t.reg 12#5 = (request origin).inverses.base := by
  refine ⟨p.1.trans ?_,p.2.1.trans ?_,p.2.2.1.trans ?_⟩
  · rw [first,h.work];rfl
  · rw [second,pc,BitVec.add_assoc];rfl
  · rw [third,h.work];rfl

end Crypto.Kzg.ProofImpl.RISCV64
