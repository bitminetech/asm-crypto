import Proofs.BlsClearCofactor.ARMLinked
import Proofs.BlsG2MulNegX.ARMSerial
import Proofs.BlsG2MulNegX.ARMOriginal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsClearCofactor.ARM64
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)

open Crypto.BlsG2MulNegX.ARM64 (Trace Resources clipped CallRoute native_call
  pos neg point inputPoint scopeAt Resumed Same platform_of_reg)
open Crypto.BlsG2MulNegX (positive negative)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg restore_linked_path)

def signedRoute {base : Word} (c : Resources (target base .signed)) (events : Trace) : Prop :=
  ∃ small, CallRoute (clipped c) small events

theorem signed_path {base : Word} (c : Resources (target base .signed)) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ signedRoute (base := base) c events ∧
      Resumed c.cpu out ∧ Holds out.mem (pos c.cpu) (positive (inputPoint c.cpu)) ∧
      Holds out.mem (neg c.cpu) (negative (inputPoint c.cpu)) ∧
      ∀ p, ¬(scopeAt (target base .signed) c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p := by
  let sc := scopeAt (target base .signed) c.cpu
  let child := clipped c
  have projected : child.cpu = view sc c.cpu := rfl
  obtain ⟨small,events,path,route,result⟩ := native_call child
  obtain ⟨actual,walk,viewOut,frame⟩ :=
    restore_linked_path (scope := sc) (lift_signed (base := base) path) c.cpu projected
  have caller := result.caller
  have keep := result.platform
  have status := result.status
  have plus := result.plus
  have minus := result.minus
  rw [viewOut] at status
  rw [viewOut,projected] at caller keep plus minus
  refine ⟨actual,events,walk,⟨small,route⟩,?_,?_,?_,frame⟩
  · exact ⟨⟨caller.returns, caller.stack, caller.live, caller.saved⟩,status,
      keep.vectors,keep.fpsr,keep.threadPointer,keep.regs 18#5 (by decide)⟩
  · simpa only [Holds,pos,inputPoint,point,point_view,read_view,view_mem,view_reg] using plus
  · simpa only [Holds,neg,inputPoint,point,point_view,read_view,view_mem,view_reg] using minus

theorem signed_count {base : Word} {c : Resources (target base .signed)}
    {e : Trace} (h : signedRoute (base := base) c e) :
    e.length ≤ BlsG2MulNegX.ARM64.stepsBound := by
  obtain ⟨_,a⟩ := h
  exact BlsG2MulNegX.ARM64.call_count a

theorem signed_public {base : Word} {c d : Resources (target base .signed)}
    {e f : Trace} (h : signedRoute (base := base) c e) (j : signedRoute (base := base) d f)
    (same : Same c.cpu d.cpu) : e = f := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := j
  exact BlsG2MulNegX.ARM64.call_events a b ⟨same.stack,same.src,same.posEq,same.negEq,same.link⟩

#print axioms signed_path
end Crypto.BlsClearCofactor.ARM64
