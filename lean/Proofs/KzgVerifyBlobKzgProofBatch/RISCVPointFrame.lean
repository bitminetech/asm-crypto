import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorPlan
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointNative

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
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
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := PointSetup.saved kind ctx.profile ctx.base s
  exact ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩⟩

theorem Front.child (h : Front ctx (l.scratch v) v.blobs.size i kind s) (d : Tail.Current l v caller s) :
    h.cpu.reg 2 = (frame caller).child :=
  d.child h.enter.2.2.2.2.2.2

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i kind s) :
    Caller.Effect l v (frame caller) s.mem h.cpu.mem := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2]
  exact Caller.Effect.refl _ _ _ _

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i kind s) (ret : t.reg 2 = h.cpu.reg 2) :
    t.reg 2 = s.reg 2 := by
  exact ret.trans h.enter.2.2.2.2.2.2

theorem savedHeld (h : t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 25 = s.reg 25 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 27 = s.reg 27 ∧
    t.reg 8 = s.reg 8 ∧
    t.reg 24 = s.reg 24) : Held s t := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := h
  exact ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩⟩

#print axioms Front.registers
#print axioms Front.child
#print axioms Front.effect
#print axioms Front.restored
#print axioms savedHeld
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointFront
