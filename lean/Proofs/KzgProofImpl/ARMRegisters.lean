import Proofs.KzgBatchInverse.Zero
import Proofs.KzgProofImpl.ARMCalls
import Proofs.KzgProofImpl.ARMCapture
import Proofs.KzgProofImpl.Operands

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Kzg.BatchInverse (Stack slot scaled)
open Crypto.Kzg.ProofImpl.Image
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Baseline (Address)
open Arm64 (State)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

structure Registers (origin s : State) : Prop where
  stack : s.sp = (layoutAt origin).low
  settings : s.readReg64 .x19 = (request origin).settings
  poly : s.readReg64 .x20 = (request origin).poly
  z : s.readReg64 .x21 = (request origin).z
  work : s.readReg64 .x22 = (request origin).work
  proof : s.readReg64 .x23 = (request origin).proof
  y : s.readReg64 .x24 = (request origin).y

variable {s t origin : State} {i : Nat} {k : Field}

theorem Initialized.registers (h : Initialized origin s) : Registers origin s := by
  exact ⟨h.stack,h.settings,h.poly,h.z,h.work,h.proof,h.y⟩

def Cursor (origin s : State) (i : Nat) (k : Field) :=
  Registers origin s ∧ s.readReg64 .x25 = BitVec.ofNat 64 i ∧
    (k = .scale → s.readReg64 .x27 = (slot (request origin).quotient i).base)

theorem Cursor.operands (h : Cursor origin s i k) :
    first s k.site = (k.left (request origin) (layoutAt origin) i).base ∧
    second s k.site = (k.right (request origin) (layoutAt origin) i).base ∧
    third s k.site = (k.dest (request origin) (layoutAt origin) i).base := by
  obtain ⟨r,idx,extra⟩ := h
  cases k <;> simp only [Field.site,Field.left,Field.right,Field.dest,first,second,third,
    r.z,r.y,r.poly,r.work,idx,scaled,Request.point,Request.value,Request.input,Request.roots,
    Request.shifted,Request.denom,Request.inverses,Request.quotient,Request.scratch,
    regionSlice,slot,BitVec.add_zero]
  all_goals repeat' apply And.intro
  all_goals first | rfl | exact extra rfl | bv_omega

theorem field_parameters (h : Cursor origin s i k) (p : Prepared k.site s t) :
    t.readReg64 .x0 = (k.left (request origin) (layoutAt origin) i).base ∧
    t.readReg64 .x1 = (k.right (request origin) (layoutAt origin) i).base ∧
    t.readReg64 .x2 = (k.dest (request origin) (layoutAt origin) i).base :=
  ⟨p.1.trans h.operands.1,p.2.1.trans h.operands.2.1,p.2.2.1.trans h.operands.2.2⟩

theorem batch_parameters (h : Registers origin s) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (startPC .batch)) (p : Prepared .batch s t) :
    t.readReg64 .x0 = (request origin).denom.base ∧
    t.readReg64 .x1 = base + BitVec.ofInt 64 arm64CountDelta ∧
    t.readReg64 .x2 = (request origin).inverses.base := by
  refine ⟨p.1.trans ?_,p.2.1.trans ?_,p.2.2.1.trans ?_⟩
  · rw [first,h.work];rfl
  · rw [second,pc,BitVec.add_assoc];rfl
  · rw [third,h.work];rfl

end Crypto.Kzg.ProofImpl.ARM64
