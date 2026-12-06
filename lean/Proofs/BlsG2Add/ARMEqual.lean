import Proofs.BlsG2Add.ARMCallFacts
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsG2Double.ARM64 (ReturnFacts)
abbrev LinkedSchedule (base : Word) {scope : BorrowScope} :=
  Crypto.ARM64.Linked.LinkedSchedule (fun which : Image => which.program base) (scope := scope)

structure Call (base : Word) where
  invocation : Invocation base
  alignedCode : base.toNat % 4 = 0

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.invocation.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (initialPoint c.cpu false) (initialPoint c.cpu true)
  caller : ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem transport {base : Word} (c : Invocation base) {serialOut scheduledOut : Arm64.State}
    (cpu : CPUProjection serialOut = CPUProjection scheduledOut)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialOut.mem scheduledOut.mem)
    (serial : CallResult c serialOut)
    (platform : Crypto.AES128CTR.ARM64.RegisterFrame keepPlatform c.cpu serialOut) :
    Result c scheduledOut := by
  have reg (r : Arm64.Reg) : scheduledOut.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  have observed : pointValue scheduledOut.mem (layout c.cpu).destination =
      pointValue serialOut.mem (layout c.cpu).destination :=
    memory_point_agrees c.outputValid (fun p hit => (cells p (.inr (.inl hit))).symm)
  refine ⟨observed.trans serial.value,
    ⟨(congrArg Arm64.State.pc cpu).symm.trans serial.caller.returns,
      (congrArg Arm64.State.sp cpu).symm.trans serial.caller.stack,
      (congrArg Arm64.State.status cpu).symm.trans serial.caller.live,
      fun i => (reg _).trans (serial.caller.saved i)⟩,
    (reg .x0).trans serial.status,
    ⟨(reg .x18).trans (platform.regs 18 (by decide)),
      (congrArg Arm64.State.vregs cpu).symm.trans platform.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩,?_⟩
  intro p protectedByte notWritten
  exact (cells p protectedByte).symm.trans
    (serial.outside p (fun hit => notWritten (.inr hit)) (fun hit => notWritten (.inl hit)))

private theorem checked_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ serialOut out events, CallRoute c.invocation serialOut events ∧
      LinkedSchedule base env 0 c.invocation.cpu events out ∧ Result c.invocation out ∧
      ∀ event ∈ events, CallAccess (scopeAt base c.invocation.cpu) (observedAccessEvent event) := by
  let call := c.invocation
  obtain ⟨serialOut,events,path,trace,capturedResult⟩ := native_call call c.alignedCode
  obtain ⟨out,schedule,cpu,memory⟩ := path.scheduled env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨serialOut,out,events,trace,schedule,transport call cpu memory capturedResult (call_platform trace),
    path.borrowed_accesses call.permissions⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.invocation.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.invocation
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => LinkedSchedule base env 0 c.invocation.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule base env 0 c.invocation.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.invocation.cpu b.invocation.cpu

namespace bls_g2_add

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,out,events,trace,run,result,perm⟩ := checked_call c env
    exact ⟨out,events,run,(call_count trace).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ perm e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,outA,e,traceA,runA,_,_⟩ := checked_call a envA
    obtain ⟨_,outB,f,traceB,runB,_,_⟩ := checked_call b envB
    rw [← call_events a.invocation b.invocation same traceA traceB] at runB
    exact ⟨outA,outB,e,e.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g2_add
end Crypto.BlsG2Add.ARM64
