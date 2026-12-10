import Proofs.BlsFpMul.ARMStandardTransport
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519FeMul.ARM64AmbientSchedule

namespace Crypto.BlsFpMul.ARM64.StandardCall.Ambient

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_mem code_view view_scoped restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

private noncomputable def clipped {base : Address} (c : Call base) : Invocation base := by
  let sc := mulScope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    live := c.live
    codeLoaded := ?_
    codeExtent := c.codeExtent
    constantsExtent := c.constantsExtent
    constantsMatch := ?_
    inverseMatch := ?_
    valid := ?_
    resultExtent := c.resultExtent
    leftExtent := c.leftExtent
    rightExtent := c.rightExtent
    stackExtent := c.stackExtent
    codeDisjoint := c.codeDisjoint
    constantsDisjoint := c.constantsDisjoint
    leftDisjoint := c.leftDisjoint
    rightDisjoint := c.rightDisjoint
    stackCode := c.stackCode
    stackConstants := c.stackConstants
    stackLeft := c.stackLeft
    stackRight := c.stackRight
    stackOutput := c.stackOutput
    alignedResult := c.alignedResult
    alignedLeft := c.alignedLeft
    alignedRight := c.alignedRight
    alignedStack := c.alignedStack
    alignedReturn := c.alignedReturn
    readLeft := ?_
    readRight := ?_
    readConstants := ?_
    writeResult := ?_
    readStack := ?_
    writeStack := ?_
    permissions := ?_ }
  · rw [view_mem]
    apply code_view c.codeLoaded
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i
      (by simpa [StandardPublic.program, Crypto.Poly1305.ARM64.routineImage, imageRegion] using hi)))
  · simpa only [view_mem, tableInput, Crypto.BlsFpNeg.ARM64.readWords, restricted_read64, rightAddr, Crypto.BlsFp12Mul.ARM64.view_reg] using c.constantsMatch
  · simpa only [view_mem, restricted_read64] using c.inverseMatch
  · simpa only [view_mem, tableInput, Crypto.BlsFpNeg.ARM64.readWords, restricted_read64, rightAddr, Crypto.BlsFp12Mul.ARM64.view_reg] using c.valid
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inl hp, fun h => c.leftDisjoint p ⟨h, hp⟩⟩))) (c.readLeft p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inr hp, fun h => c.rightDisjoint p ⟨h, hp⟩⟩))) (c.readRight p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl hp))) (c.readConstants p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inl hp) (c.writeResult p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inr (.inr hp)) (c.readStack p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write (.inr hp) (c.writeStack p hp)
  · rw [view_mem]
    exact view_scoped sc c.cpu.mem

def CallEnvironment {base : Address} (c : Call base) :=
  BorrowEnvironment (mulScope base c.cpu) (fun _ => True)

private theorem scheduled {base : Address} (c : Call base) (env : CallEnvironment c) :
    ∃ out events, Replay (StandardPublic.program base) c.cpu stagedCode events (run c.cpu) ∧
      ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out ∧
      events.length ≤ 456 ∧ CallResult c out ∧
      ∀ e ∈ events, CallAccess (mulScope base c.cpu) (observedAccessEvent e) := by
  obtain ⟨result, facts⟩ := callSerialFacts c
  obtain ⟨events, path⟩ := pathOfCall c facts.running
  let small := clipped c
  obtain ⟨_, smallFacts⟩ := callSerialFacts small.toCall
  obtain ⟨smallEvents, smallPath⟩ := pathOfCall small.toCall smallFacts.running
  have same : PublicRegisters (StandardTrace.publicArgs .entry) small.cpu c.cpu :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have trace := StandardPublic.public_trace smallPath path same
  have owned := smallPath.borrowed_accesses allowedCode small.permissions
  rw [trace] at owned
  obtain ⟨out, actual, cpu, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned
    path allowedCode env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, path, actual, by rw [path.event_count, stepCount], transportCall c facts cpu cells, owned⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := CallEnvironment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => mulScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := CallResult
  stepBound := fun _ => 456
  scheduled := fun {base} c env events out => ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution (StandardPublic.program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (StandardTrace.publicArgs .entry) a.cpu b.cpu

namespace bls_fp_mul_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled c env
    exact ⟨out, events, native, bound, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, nativeA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, nativeB, _, _, _⟩ := scheduled b envB
    rw [← StandardPublic.public_trace runA runB same] at nativeB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_mul_standard
end Crypto.BlsFpMul.ARM64.StandardCall.Ambient
