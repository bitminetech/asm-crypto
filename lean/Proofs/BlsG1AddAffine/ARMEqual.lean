import Proofs.BlsG1AddAffine.ARMPlatform
import Proofs.BlsG1AddAffine.ARMCount
import Proofs.BlsG1AddAffine.ARMTranscriptTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG1AddAffine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue readPoint decode onCurve)
open Crypto.BlsG1Double.ARM64 (protectedRegister)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)

structure Call (base : Word) where
  invocation : Invocation base
  alignedCode : base.toNat % 4 = 0
  firstOnCurve : onCurve (decode (readPoint invocation.cpu.mem (layout invocation.cpu).first))
  affineOnCurve : onCurve (decodeAffine (readAffine invocation.cpu.mem (layout invocation.cpu).second))

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.invocation.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination =
    reference (readPoint c.cpu.mem (layout c.cpu).first) (readAffine c.cpu.mem (layout c.cpu).second)
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  platform : out.readReg64 .x18 = c.cpu.readReg64 .x18 ∧ out.vregs = c.cpu.vregs ∧
    out.fpsr = c.cpu.fpsr ∧ out.tpidrEl0 = c.cpu.tpidrEl0
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Word} (c : Invocation base) {a b : Arm64.Memory}
    (holds : SameCellsOn (scopeAt base c.cpu).protected a b) :
    pointValue a (layout c.cpu).destination = pointValue b (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue a (p+BitVec.ofNat 64 (48 * Fin.val i)) =
      Crypto.BlsFp2Mul.fieldValue b (p+BitVec.ofNat 64 (48 * Fin.val i)) := by
    let region := slice (pointRegion p) (48 * Fin.val i) 48
    have fit : 48 * Fin.val i+48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have word := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ word
    intro addr hit
    exact holds addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) addr hit)))
  have one := read 0
  change Crypto.BlsFp2Mul.fieldValue a (p+0#64) = Crypto.BlsFp2Mul.fieldValue b (p+0#64) at one
  rw [BitVec.add_zero] at one
  exact Prod.ext one (Prod.ext (read 1) (read 2))

private theorem transport {base : Word} (c : Invocation base) {serialOut scheduledOut : Arm64.State}
    (cpu : CPUProjection serialOut = CPUProjection scheduledOut)
    (cells : SameCellsOn (scopeAt base c.cpu).protected serialOut.mem scheduledOut.mem)
    (serial : SerialResult c serialOut)
    (platform : Crypto.AES128CTR.ARM64.RegisterFrame protectedRegister c.cpu serialOut) :
    Result c scheduledOut := by
  have reg (r : Arm64.Reg) : scheduledOut.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  refine ⟨(output_agrees c cells).symm.trans serial.value,
    ⟨(congrArg Arm64.State.pc cpu).symm.trans serial.caller.returns,
      (congrArg Arm64.State.sp cpu).symm.trans serial.caller.stack,
      (congrArg Arm64.State.status cpu).symm.trans serial.caller.live,
      fun i => (reg _).trans (serial.caller.saved i)⟩,
    (reg .x0).trans serial.status,
    ⟨(reg .x18).trans (platform.regs 18 (by decide)),
      (congrArg Arm64.State.vregs cpu).symm.trans platform.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans platform.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans platform.threadPointer⟩, ?_⟩
  intro p protectedByte notWritten
  exact (cells p protectedByte).symm.trans (serial.frame p (fun h => notWritten (.inr h)) (fun h => notWritten (.inl h)))

private theorem checked_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ serialOut out events, Transcript c.invocation serialOut events ∧
      LinkedSchedule base env 0 c.invocation.cpu events out ∧ Result c.invocation out ∧
      ∀ event ∈ events, CallAccess (scopeAt base c.invocation.cpu) (observedAccessEvent event) := by
  let call := c.invocation
  obtain ⟨serialOut,events,path,trace,capturedResult⟩ := serial call
  obtain ⟨out,schedule,cpu,memory⟩ := path.scheduled env call.permissions 0 call.cpu rfl (fun _ _ => rfl)
  exact ⟨serialOut,out,events,trace,schedule,transport call cpu memory capturedResult (family_platform path),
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

namespace bls_g1_add_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_,out,events,trace,run,result,perm⟩ := checked_call c env
    exact ⟨out,events,run,(transcript_count trace),result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ perm e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,outA,e,traceA,runA,_,_⟩ := checked_call a envA
    obtain ⟨_,outB,f,traceB,runB,_,_⟩ := checked_call b envB
    rw [← transcript_public a.invocation b.invocation same traceA traceB] at runB
    exact ⟨outA,outB,e,e.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_affine
end Crypto.BlsG1AddAffine.ARM64
