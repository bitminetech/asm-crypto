import Proofs.BlsG2MulNegX.ARMSerial
import Proofs.BlsG2MulNegX.ARMOriginal
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2MulNegX.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

open Crypto.BlsG1Double.ARM64 (ReturnFacts)

open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)

structure Call (base : Word) where
  invocation : Resources base

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.invocation.cpu) (fun _ => True)

structure Result {base : Word} (c : Resources base) (out : Arm64.State) : Prop where
  plus : Holds out.mem (pos c.cpu) (positive (inputPoint c.cpu))
  minus : Holds out.mem (neg c.cpu) (negative (inputPoint c.cpu))
  projective : BlsG2Double.onCurve (inputPoint c.cpu) →
    agrees (inputPoint c.cpu) (BlsG2Double.decode (readPoint out.mem (pos c.cpu)))
      (BlsG2Double.decode (readPoint out.mem (neg c.cpu)))
  caller : ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem full_abi {base : Word} {c : Invocation base} {t : Arm64.State}
    (facts : ReturnFacts c.cpu t) (kept : Platform c.cpu t) : ModeledCPUABI c.cpu t := by
  refine ⟨?_, facts.stack, kept.vectors, kept.fpsr, kept.threadPointer⟩
  funext i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
  fin_cases i <;> first
    | exact facts.saved 0
    | exact facts.saved 1
    | exact facts.saved 2
    | exact facts.saved 3
    | exact facts.saved 4
    | exact facts.saved 5
    | exact facts.saved 6
    | exact facts.saved 7
    | exact facts.saved 8
    | exact facts.saved 9
    | exact facts.saved 10
    | exact facts.saved 11
    | apply kept.regs; decide

def Executed {base : Word} (c : Call base) (env : c.Environment) (events : List InstructionObservation)
    (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.invocation.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.invocation.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.invocation.cpu events serial ∧
    Holds serial.mem (pos c.invocation.cpu) (positive (inputPoint c.invocation.cpu)) ∧
    Holds serial.mem (neg c.invocation.cpu) (negative (inputPoint c.invocation.cpu)) ∧
    ∀ p, ¬(scopeAt base c.invocation.cpu).exclusive p → serial.mem.cells p = c.invocation.cpu.mem.cells p

theorem scheduled_fpcr {base : Word} (c : Call base) (env : c.Environment) {out : Arm64.State}
    {events : List InstructionObservation}
    (scheduled : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.invocation.cpu events out)
    (fpcr : BitVec 32) : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.invocation.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule scheduled fpcr

private theorem checked_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ smallOut out events, CallRoute (clipped c.invocation) smallOut events ∧
      Executed c env events out ∧ Result c.invocation out ∧
      ∀ event ∈ events, CallAccess (scopeAt base c.invocation.cpu) (observedAccessEvent event) := by
  let call := c.invocation
  let small := clipped call
  have projected : small.cpu = view (scopeAt base call.cpu) call.cpu := rfl
  obtain ⟨smallOut, events, path, trace, result⟩ := native_call small
  have owned : ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
    rw [← scope_view base (scopeAt base call.cpu) call.cpu, ← projected]
    exact path.borrowed_accesses small.permissions
  obtain ⟨nativeOut, native, endpoint, frame⟩ := restore_linked_path path call.cpu projected
  obtain ⟨out, schedule, finalCpu, memory⟩ := native.scheduled_owned env owned 0 call.cpu rfl (fun _ _ => rfl)
  have plus : Holds nativeOut.mem (pos call.cpu) (positive (inputPoint call.cpu)) := by
    have expected := result.plus
    rw [endpoint, projected] at expected
    simpa only [Holds,pos,inputPoint,point,point_view,read_view,view_mem,view_reg] using expected
  have minus : Holds nativeOut.mem (neg call.cpu) (negative (inputPoint call.cpu)) := by
    have expected := result.minus
    rw [endpoint, projected] at expected
    simpa only [Holds,neg,inputPoint,point,point_view,read_view,view_mem,view_reg] using expected
  have final : CPUProjection smallOut = CPUProjection out := by rw [endpoint]; exact finalCpu
  have abi := modeled_abi_of_projection call.cpu small.cpu smallOut out rfl final (full_abi (c := small) result.caller result.platform)
  have reg (r : Arm64.Reg) : out.readReg64 r = smallOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) final).symm
  have posOut := plus.preserve (n := out.mem) (call.destValid .pos)
    (fun p hit => (memory p (.inr ⟨.pos,hit⟩)).symm)
  have negOut := minus.preserve (n := out.mem) (call.destValid .neg)
    (fun p hit => (memory p (.inr ⟨.neg,hit⟩)).symm)
  refine ⟨smallOut, out, events, trace, ⟨schedule, scheduled_fpcr c env schedule, nativeOut, native, plus, minus, frame⟩,
    ⟨posOut, negOut, fun h => signed_result h posOut negOut, ?_, (reg .x0).trans result.status, abi, ?_⟩, owned⟩
  · exact ⟨(congrArg Arm64.State.pc final).symm.trans result.caller.returns,
      abi.stack, (congrArg Arm64.State.status final).symm.trans result.caller.live,
      fun i => (reg _).trans (result.caller.saved i)⟩
  · exact fun p held away => (memory p held).symm.trans (frame p away)

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.invocation.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.invocation
  stepBound := fun _ => stepsBound
  scheduled := Executed
  costed := fun c env profile events out cost => Executed c env events out ∧ cost = (events.map profile).sum
  samePublic a b := Same a.invocation.cpu b.invocation.cpu

namespace bls_g2_mul_neg_x

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_,out,events,trace,run,result,perm⟩ := checked_call c env
    exact ⟨out,events,run,call_count trace,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ perm e he⟩
  · intro base a b envA envB same profile
    obtain ⟨_,outA,e,traceA,runA,_,_⟩ := checked_call a envA
    obtain ⟨_,outB,f,traceB,runB,_,_⟩ := checked_call b envB
    have publics : Same (clipped a.invocation).cpu (clipped b.invocation).cpu :=
      ⟨same.stack, same.src, same.posEq, same.negEq, same.link⟩
    rw [← call_events traceA traceB publics] at runB
    exact ⟨outA,outB,e,(e.map profile).sum,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g2_mul_neg_x
end Crypto.BlsG2MulNegX.ARM64
