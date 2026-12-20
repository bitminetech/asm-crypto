import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorPlan
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointNative

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

theorem Front.registers (h : Front ctx (l.scratch v) v.blobs.size i kind s) : Held s h.cpu := by
  rw [h.actual]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := PointSetup.saved kind ctx.profile ctx.base s h.start.read
  exact ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,a8⟩

theorem Front.child (h : Front ctx (l.scratch v) v.blobs.size i kind s) (d : Tail.Current l v caller s) :
    h.cpu.sp = (frame caller).child :=
  d.child h.enter.2.2.2.2.2.2.1

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i kind s) :
    Caller.Effect l v (frame caller) s.mem h.cpu.mem := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1]
  exact Caller.Effect.refl _ _ _ _

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i kind s) (ret : t.sp = h.cpu.sp) :
    t.sp = s.sp := by
  exact ret.trans h.enter.2.2.2.2.2.2.1

theorem savedHeld (h : t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x28 = s.readReg64 .x28) : Held s t := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := h
  exact ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,a8⟩

#print axioms Front.registers
#print axioms Front.child
#print axioms Front.effect
#print axioms Front.restored
#print axioms savedHeld
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointFront
