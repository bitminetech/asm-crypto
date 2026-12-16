import Proofs.BlsClearCofactor.ARMLinked
import Proofs.BlsG2MulNegX.ARMChildren
import Proofs.BlsG2MulNegX.Curve
import Proofs.BlsG2Mul.ARMOriginal
import Proofs.BlsG2Neg.ARM64Equal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (State Memory)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_pc view_live restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.BlsG2Neg.ARM64 (samePlatform)
open Crypto.HMACSHA256.ARM64 (savedRegister)

open Crypto.BlsG2MulNegX.ARM64 (Trace Resumed)

open Crypto.BlsG2Neg (pointAt)
open Crypto.BlsG2Neg.ARM64 (AmbientInvocation clipped inputAddress outputAddress scope
  prepared_call prepare_callee fp2_returned serial_frame actual_path serial_result pointAt_view)

def negRoute {base : Word} (c : AmbientInvocation (target base .neg)) (events : Trace) : Prop :=
  ∃ a b d, BlsG2Neg.ARM64.Path (clipped c) a b d ∧ events =
    a ++ [instructionObservation BlsG2Neg.ARM64.call (BlsG2Neg.ARM64.prepared (clipped c).cpu)] ++ b ++ d

theorem neg_path {base : Word} (c : AmbientInvocation (target base .neg)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ negRoute (base := base) c events ∧
      Resumed c.cpu out ∧ BlsG2Neg.EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu))
        (pointAt out.mem (outputAddress c.cpu)) ∧
      ∀ p, ¬(scope (target base .neg) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let v := clipped c
  have start := prepared_call v
  have ready := prepare_callee v start
  have returned := fp2_returned v ready
  have finished := serial_frame start returned
  obtain ⟨a,b,d,replay⟩ := actual_path v start ready returned finished
  obtain ⟨actual,walk,projected,frame⟩ := restore_linked_path (scope := scope (target base .neg) c.cpu)
    (lift_neg (base := base) replay.linked) c.cpu (by rfl)
  have result := serial_result v start returned finished
  rw [projected] at result
  refine ⟨actual,_,walk,⟨a,b,d,replay,rfl⟩,?_,?_,frame⟩
  · exact ⟨⟨result.returns,result.stack,result.live,result.saved⟩,result.statusCode,result.platform⟩
  · have eth := result.ethlib
    change BlsG2Neg.EthLibResult (pointAt (view (scope (target base .neg) c.cpu) c.cpu).mem (inputAddress c.cpu))
      (pointAt (view (scope (target base .neg) c.cpu) actual).mem (outputAddress c.cpu)) at eth
    simpa only [pointAt_view] using eth

theorem neg_count {base : Word} {c : AmbientInvocation (target base .neg)}
    {e : Trace} (h : negRoute (base := base) c e) : e.length ≤ 107 := by
  obtain ⟨_,_,_,a,rfl⟩ := h
  exact BlsG2Neg.ARM64.trace_bound a

theorem neg_public {base : Word} {c d : AmbientInvocation (target base .neg)}
    {e f : Trace} (h : negRoute (base := base) c e) (j : negRoute (base := base) d f)
    (same : BlsG2Neg.ARM64.SamePublic (clipped c) (clipped d)) : e = f := by
  obtain ⟨_,_,_,a,rfl⟩ := h
  obtain ⟨_,_,_,b,rfl⟩ := j
  exact BlsG2Neg.ARM64.public_trace same a b


#print axioms neg_path
end Crypto.BlsClearCofactor.ARM64
