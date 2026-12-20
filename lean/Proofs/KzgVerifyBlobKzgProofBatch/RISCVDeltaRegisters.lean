import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTailFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

theorem held (first : Bool) (p : Placement) (base : BitVec 64) (s : CPU) :
    Tail.Held s (launch first p base s) := by
  cases first <;> refine ⟨?_⟩
  all_goals constructor <;> simp (config := {decide := true}) [launch,Calls.entered,execute,ops,
    mov,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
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
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.RISCV64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

theorem Front.registers (h : Front ctx (l.scratch v) v.blobs.size i p s) : Held s h.cpu := by
  rw [h.actual]
  exact DeltaArgs.held _ _ _ _

theorem Front.stack (h : Front ctx (l.scratch v) v.blobs.size i p s) (d : Tail.Current l v caller s) :
    h.cpu.reg 2 = (frame caller).child :=
  d.child h.enter.2.2.2.2.2

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i p s) :
    Caller.Effect l v (frame caller) s.mem h.cpu.mem := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2]
  exact Caller.Effect.refl _ _ _ _

#print axioms Front.registers
#print axioms Front.stack
#print axioms Front.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
