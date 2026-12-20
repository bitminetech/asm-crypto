import Proofs.KzgVerifyBlobKzgProofBatch.ARMTailFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

theorem held (first : Bool) (p : Placement) (base : BitVec 64) (s : State) (access : Granted first s) :
    Tail.Held s (launch first p base s) := by
  cases first
  case' true =>
    obtain ⟨align,a⟩ := access rfl
    simp [State.spAligned] at align
  all_goals refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [*,launch,Calls.entered,State.setPC,runDecoded,ops,Calculate.indexed,
    execInstWithSvc,execAddSubShift,execAddSubImm,evalAddSub,addWithCarry64_add,
    shiftVal,shift64,execLdr,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,RegFile.read,RegFile.write,State.advancePC,
    State.spAligned,BitVec.add_assoc]

#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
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
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.ARM64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.ARM64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

theorem Front.registers (h : Front ctx (l.scratch v) v.blobs.size i p s) : Held s h.cpu := by
  rw [h.actual]
  exact DeltaArgs.held _ _ _ _ h.start.read

theorem Front.stack (h : Front ctx (l.scratch v) v.blobs.size i p s) (d : Tail.Current l v caller s) :
    h.cpu.sp = (frame caller).child :=
  d.child h.enter.2.2.2.2.2.1

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i p s) :
    Caller.Effect l v (frame caller) s.mem h.cpu.mem := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.1]
  exact Caller.Effect.refl _ _ _ _

#print axioms Front.registers
#print axioms Front.stack
#print axioms Front.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Delta
