import Proofs.BlsG2MulNegX.ARMLinked
import Proofs.BlsG2MulNegX.Curve
import Proofs.BlsG2Mul.ARMOriginal
import Proofs.BlsG2Neg.ARM64Equal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2MulNegX.ARM64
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

abbrev Trace := List InstructionObservation

structure Resumed (s out : State) : Prop where
  caller : ReturnFacts s out
  status : out.readReg64 .x0 = 0#64
  platform : samePlatform s out

def mulRoute {base : Word} (c : BlsG2Mul.ARM64.Resources (mulBase base)) (events : Trace) : Prop :=
  ∃ small, BlsG2Mul.ARM64.CallRoute (BlsG2Mul.ARM64.clipped c) small events

theorem mul_path {base : Word} (c : BlsG2Mul.ARM64.Resources (mulBase base)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ mulRoute (base := base) c events ∧
      Resumed c.cpu out ∧ BlsG2Mul.Holds out.mem (BlsG2Mul.ARM64.output c.cpu)
        (BlsG2Mul.reference (BlsG2Mul.ARM64.inputScalar c.cpu) (BlsG2Mul.ARM64.inputPoint c.cpu)) ∧
      ∀ p, ¬(BlsG2Mul.ARM64.scopeAt (mulBase base) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := BlsG2Mul.ARM64.scopeAt (mulBase base) c.cpu
  let child := BlsG2Mul.ARM64.clipped c
  obtain ⟨small,events,path,route,result⟩ := BlsG2Mul.ARM64.native_call child
  obtain ⟨actual,walk,viewOut,frame⟩ :=
    restore_linked_path (scope := sc) (lift_mul (base := base) path) c.cpu (by rfl)
  have caller := result.caller
  have value := result.value
  have keep := result.platform
  have status := result.status
  rw [viewOut] at caller keep value status
  refine ⟨actual,events,walk,⟨small,route⟩,?_,?_,frame⟩
  · exact ⟨⟨caller.returns, caller.stack, caller.live, caller.saved⟩,status,
      keep.vectors,keep.fpsr,keep.threadPointer,keep.regs 18#5 (by decide)⟩
  · change BlsG2Mul.Holds (restrictMem sc actual.mem) (BlsG2Mul.ARM64.output c.cpu)
      (BlsG2Mul.reference (BlsG2Mul.ARM64.inputScalar (view sc c.cpu))
        (BlsG2Mul.ARM64.inputPoint (view sc c.cpu))) at value
    simpa only [BlsG2Mul.Holds,BlsG2Mul.ARM64.inputPoint,BlsG2Mul.ARM64.inputScalar,
      BlsG2Mul.ARM64.point,BlsG2Mul.ARM64.scalar,point_view,read_view,view_reg,view_mem,
      Crypto.P256.ModAdd.ARM64.readLimbs,restricted_read64] using value

theorem mul_count {base : Word} {c : BlsG2Mul.ARM64.Resources (mulBase base)}
    {e : Trace} (h : mulRoute (base := base) c e) : e.length = BlsG2Mul.ARM64.stepsBound := by
  obtain ⟨_,a⟩ := h
  exact BlsG2Mul.ARM64.call_count a

theorem mul_public {base : Word} {c d : BlsG2Mul.ARM64.Resources (mulBase base)}
    {e f : Trace} (h : mulRoute (base := base) c e) (j : mulRoute (base := base) d f)
    (same : BlsG2Mul.ARM64.Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := j
  exact BlsG2Mul.ARM64.call_events a b ⟨same.stack,same.src,same.key,same.dst,same.link⟩

open Crypto.BlsG2Neg (pointAt)
open Crypto.BlsG2Neg.ARM64 (AmbientInvocation clipped inputAddress outputAddress scope
  prepared_call prepare_callee fp2_returned serial_frame actual_path serial_result pointAt_view)

def negRoute {base : Word} (c : AmbientInvocation (negBase base)) (events : Trace) : Prop :=
  ∃ a b d, BlsG2Neg.ARM64.Path (clipped c) a b d ∧ events =
    a ++ [instructionObservation BlsG2Neg.ARM64.call (BlsG2Neg.ARM64.prepared (clipped c).cpu)] ++ b ++ d

theorem neg_path {base : Word} (c : AmbientInvocation (negBase base)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ negRoute (base := base) c events ∧
      Resumed c.cpu out ∧ BlsG2Neg.EthLibResult (pointAt c.cpu.mem (inputAddress c.cpu))
        (pointAt out.mem (outputAddress c.cpu)) ∧
      ∀ p, ¬(scope (negBase base) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let v := clipped c
  have start := prepared_call v
  have ready := prepare_callee v start
  have returned := fp2_returned v ready
  have finished := serial_frame start returned
  obtain ⟨a,b,d,replay⟩ := actual_path v start ready returned finished
  obtain ⟨actual,walk,projected,frame⟩ := restore_linked_path (scope := scope (negBase base) c.cpu)
    (lift_neg (base := base) replay.linked) c.cpu (by rfl)
  have result := serial_result v start returned finished
  rw [projected] at result
  refine ⟨actual,_,walk,⟨a,b,d,replay,rfl⟩,?_,?_,frame⟩
  · exact ⟨⟨result.returns,result.stack,result.live,result.saved⟩,result.statusCode,result.platform⟩
  · have eth := result.ethlib
    change BlsG2Neg.EthLibResult (pointAt (view (scope (negBase base) c.cpu) c.cpu).mem (inputAddress c.cpu))
      (pointAt (view (scope (negBase base) c.cpu) actual).mem (outputAddress c.cpu)) at eth
    simpa only [pointAt_view] using eth

theorem neg_count {base : Word} {c : AmbientInvocation (negBase base)}
    {e : Trace} (h : negRoute (base := base) c e) : e.length ≤ 107 := by
  obtain ⟨_,_,_,a,rfl⟩ := h
  exact BlsG2Neg.ARM64.trace_bound a

theorem neg_public {base : Word} {c d : AmbientInvocation (negBase base)}
    {e f : Trace} (h : negRoute (base := base) c e) (j : negRoute (base := base) d f)
    (same : BlsG2Neg.ARM64.SamePublic (clipped c) (clipped d)) : e = f := by
  obtain ⟨_,_,_,a,rfl⟩ := h
  obtain ⟨_,_,_,b,rfl⟩ := j
  exact BlsG2Neg.ARM64.public_trace same a b

#print axioms mul_path
#print axioms neg_path
end Crypto.BlsG2MulNegX.ARM64
