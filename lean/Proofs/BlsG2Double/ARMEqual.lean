import Proofs.BlsG2Double.ARMPlatform
import Proofs.BlsG2Double.ARMTranscriptTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

structure Call (base : Word) where
  invocation : Invocation base
  alignedCode : base.toNat % 4 = 0

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.invocation.cpu) (fun _ => True)

structure Result {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source)
  caller : ReturnFacts c.cpu out
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem output_agrees {base : Word} (c : Invocation base) {a b : Arm64.Memory}
    (holds : SameCellsOn (scopeAt base c.cpu).protected a b) :
    pointValue a (layout c.cpu).destination = pointValue b (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      (readFp2 a (p + BitVec.ofNat 64 ((96 : Nat) * i.val))).values =
      (readFp2 b (p + BitVec.ofNat 64 ((96 : Nat) * i.val))).values := by
    let region := slice (pointRegion p) (96 * i.val) 96
    have fit : 96 * i.val + 96 ≤ (pointRegion p).bytes := by change _ ≤ 288; have := i.isLt; omega
    have word := slice_valid _ _ _ c.outputValid fit (by decide : 0 < 96)
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ word
    intro addr hit
    exact holds addr (.inr (.inl (slice_inside _ _ _ c.outputValid fit (by decide) addr hit)))
  have one := read 0
  change (readFp2 a (p + 0#64)).values = (readFp2 b (p + 0#64)).values at one
  rw [BitVec.add_zero] at one
  exact Prod.ext one (Prod.ext (read 1) (read 2))

private theorem layout_view (sc : BorrowScope) (s : Arm64.State) :
    layout (view sc s) = layout s := by simp only [layout, view_reg, view_sp]

private theorem scope_view (base : Word) (sc : BorrowScope) (s : Arm64.State) :
    scopeAt base (view sc s) = scopeAt base s := by simp only [scopeAt, layout_view, stackRegion, view_sp]

private theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
    (imageAt base i).code.length = (imageRegion base i).bytes := by
  cases i <;> refine ⟨rfl, ?_⟩ <;> rfl

private noncomputable def clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := ?_
    aliases := by simpa only [layout_view] using c.aliases
    stackSource := by simpa only [layout_view] using c.stackSource
    stackOutput := by simpa only [layout_view] using c.stackOutput
    outPool := by simpa only [layout_view] using c.outPool
    outSquarePool := by simpa only [layout_view] using c.outSquarePool
    outSquared := by simpa only [layout_view] using c.outSquared
    outCode := by simpa only [layout_view] using c.outCode
    readSource := fun p h => restrict_byte_read (.inl (.inr (.inr ⟨h, fun out => c.aliases p ⟨out, h⟩⟩)))
      (c.readSource p h)
    writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (.inr h) (c.writeStack p h)
    readPool := fun p h => restrict_byte_read (.inl (.inr (.inl (.inl h)))) (c.readPool p h)
    readSquared := fun p h => restrict_byte_read (.inl (.inr (.inl (.inr (.inl h))))) (c.readSquared p h)
    readSquarePool := fun operation p h =>
      restrict_byte_read (.inl (.inr (.inl (.inr (.inr ⟨operation,h⟩))))) (c.readSquarePool operation p h)
    canonical := by simpa only [inputValue, layout_view, readFp2, view_mem, readWords, restricted_read64] using c.canonical
    modulusMatches := by simpa only [view_mem, readWords, restricted_read64] using c.modulusMatches
    inverseMatches := by simpa only [view_mem, restricted_read64] using c.inverseMatches
    squaredMatches := by simpa only [view_mem, readWords_view] using c.squaredMatches
    squareModuli := by simpa only [view_mem, readWords, restricted_read64] using c.squareModuli
    squareInverse := by simpa only [view_mem, restricted_read64] using c.squareInverse
    permissions := ?_ }
  · intro i
    apply code_view (c.code i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    change (imageRegion base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
    rw [(image_extent base i).1]
    exact caller_region_contains_offset _ (c.codeValid i) j ((image_extent base i).2 ▸ hj)
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

def Executed {base : Word} (c : Call base) (env : c.Environment) (events : List InstructionObservation)
    (out : Arm64.State) : Prop :=
  Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.invocation.cpu events out ∧
  (∀ fpcr, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
    ⟨c.invocation.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
  ∃ serial, Crypto.ARM64.Linked.LinkedExecution (imageAt base) c.invocation.cpu events serial ∧
    pointValue serial.mem (layout c.invocation.cpu).destination =
      reference (readPoint c.invocation.cpu.mem (layout c.invocation.cpu).source) ∧
    ∀ p, ¬(scopeAt base c.invocation.cpu).exclusive p → serial.mem.cells p = c.invocation.cpu.mem.cells p

theorem scheduled_fpcr {base : Word} (c : Call base) (env : c.Environment) {out : Arm64.State}
    {events : List InstructionObservation}
    (scheduled : Crypto.ARM64.Linked.LinkedSchedule (imageAt base) env 0 c.invocation.cpu events out)
    (fpcr : BitVec 32) : FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
      ⟨c.invocation.cpu, fpcr⟩ events ⟨out, fpcr⟩ :=
  lift_schedule scheduled fpcr

private theorem checked_call {base : Word} (c : Call base) (env : c.Environment) :
    ∃ smallOut out events, Transcript base (clipped c.invocation).cpu smallOut events ∧
      Executed c env events out ∧ Result c.invocation out ∧
      ∀ event ∈ events, CallAccess (scopeAt base c.invocation.cpu) (observedAccessEvent event) := by
  let call := c.invocation
  let small := clipped call
  have projected : small.cpu = view (scopeAt base call.cpu) call.cpu := rfl
  obtain ⟨smallOut, events, path, trace, result⟩ := serial small c.alignedCode
  have owned : ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (observedAccessEvent e) := by
    rw [← scope_view base (scopeAt base call.cpu) call.cpu, ← projected]
    exact path.borrowed_accesses small.permissions
  obtain ⟨nativeOut, native, endpoint, frame⟩ := restore_linked_path path.native call.cpu projected
  obtain ⟨out, schedule, finalCpu, memory⟩ := native.scheduled_owned env owned 0 call.cpu rfl (fun _ _ => rfl)
  have value : pointValue nativeOut.mem (layout call.cpu).destination =
      reference (readPoint call.cpu.mem (layout call.cpu).source) := by
    have expected := result.value
    rw [endpoint, projected] at expected
    simpa only [pointValue, readPoint, layout_view, readFp2, view_mem, readWords, restricted_read64] using expected
  have final : CPUProjection smallOut = CPUProjection out := by rw [endpoint]; exact finalCpu
  have abi := modeled_abi_of_projection call.cpu small.cpu smallOut out rfl final (full_abi result.caller trace)
  have reg (r : Arm64.Reg) : out.readReg64 r = smallOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) final).symm
  refine ⟨smallOut, out, events, trace, ⟨schedule, scheduled_fpcr c env schedule, nativeOut, native, value, frame⟩,
    ⟨(output_agrees call memory).symm.trans value, ?_, abi, ?_⟩, owned⟩
  · exact ⟨(congrArg Arm64.State.pc final).symm.trans result.caller.returns,
      abi.stack, (congrArg Arm64.State.status final).symm.trans result.caller.live,
      (reg .x0).trans result.caller.status, fun i => (reg _).trans (result.caller.saved i)⟩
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
  samePublic a b := SamePublic a.invocation.cpu b.invocation.cpu

namespace bls_g2_double

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨_,out,events,trace,run,result,perm⟩ := checked_call c env
    exact ⟨out,events,run,(transcript_count trace).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ perm e he⟩
  · intro base a b envA envB same profile
    obtain ⟨_,outA,e,traceA,runA,_,_⟩ := checked_call a envA
    obtain ⟨_,outB,f,traceB,runB,_,_⟩ := checked_call b envB
    have publics : SamePublic (clipped a.invocation).cpu (clipped b.invocation).cpu :=
      ⟨same.src, same.dst, same.stack, same.link⟩
    rw [← transcript_public (clipped a.invocation) (clipped b.invocation) publics traceA traceB] at runB
    exact ⟨outA,outB,e,(e.map profile).sum,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g2_double
end Crypto.BlsG2Double.ARM64
