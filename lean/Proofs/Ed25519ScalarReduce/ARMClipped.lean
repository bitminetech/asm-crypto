import Proofs.Ed25519ScalarReduce.ARMTailTrace
import Proofs.Ed25519ScalarReduce.ARMScheduled
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519ScalarReduce.ARMOwned

namespace Crypto.Ed25519.ScalarReduce.ARM64
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scopeAt base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion]
  have stackEq : localsRegion (view sc c.cpu) = localsRegion c.cpu := by rfl
  refine { cpu := view sc c.cpu, entry := by simpa using c.entry, live := by simpa using c.live,
           code := ?_, codeValid := c.codeValid, pool := ?_, poolWords := ?_, input := ?_, stack := ?_,
           outputValid := ?_, inputOutput := ?_, stackWrite := ?_, outputWrite := ?_, stackInput := ?_,
           stackOutput := ?_, stackPool := ?_, outputPool := ?_, stackCode := ?_, outputCode := ?_,
           alignedStack := ?_, alignedReturn := ?_, inputAligned := ?_, outputAligned := ?_, poolAligned := c.poolAligned }
  · intro t
    rw [view_mem]
    apply code_view (c.code t)
    intro i hi
    apply Or.inl
    apply Or.inl
    refine ⟨t, ?_⟩
    have address : (Text.program base t).base = (Text.region base t).base := by cases t <;> rfl
    rw [address]
    apply caller_region_contains_offset _ (c.codeValid t)
    cases t <;> simpa [Text.program, Text.region, ScalarMul.ARM64.programRegion,
      ScalarAdd.ARM64.programRegion, ScalarMul.ARM64.program, ScalarAdd.ARM64.program,
      program, Crypto.Poly1305.ARM64.routineImage] using hi
  · refine ⟨c.pool.valid, ?_⟩
    intro p hp
    rw [view_mem]
    exact restrict_byte_read (Or.inl (Or.inr (Or.inl hp))) (c.pool.read p hp)
  · intro i
    simpa [view, restricted_read64] using c.poolWords i
  · refine ⟨by simpa [inputEq] using c.input.valid, ?_⟩
    intro p hp
    rw [inputEq] at hp
    rw [view_mem]
    apply restrict_byte_read _ (c.input.read p hp)
    exact Or.inl (Or.inr (Or.inr ⟨hp, fun out => c.inputOutput p ⟨hp, out⟩⟩))
  · refine ⟨by simpa [stackEq] using c.stack.valid, ?_⟩
    intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_read (Or.inr (Or.inl hp)) (c.stack.read p hp)
  · simpa [outputEq] using c.outputValid
  · simpa [inputEq, outputEq] using c.inputOutput
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem]
    exact restrict_byte_write (Or.inl hp) (c.stackWrite p hp)
  · intro p hp
    rw [outputEq] at hp
    rw [view_mem]
    exact restrict_byte_write (Or.inr hp) (c.outputWrite p hp)
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [stackEq] using c.stackPool
  · simpa [outputEq] using c.outputPool
  · simpa [stackEq] using c.stackCode
  · simpa [outputEq] using c.outputCode
  · simpa [Arm64.State.spAligned] using c.alignedStack
  · simpa using c.alignedReturn
  · simpa [inputEq] using c.inputAligned
  · simpa [outputEq] using c.outputAligned

theorem Invocation.clipped_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scopeAt base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scopeAt, inputRegion, outputRegion, localsRegion] using
    (view_scoped (scopeAt base c.cpu) c.cpu.mem)


theorem Invocation.scheduled_ambient {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ out, Crypto.ARM64.Linked.LinkedSchedule (Text.program base) env 0 call.cpu (wholeEvents call.cpu) out ∧
      Result call out ∧
      ∀ event ∈ wholeEvents call.cpu, CallAccess (scopeAt base call.cpu) (observedAccessEvent event) := by
  have native := call.whole_exact_events
  have small := call.clipped.whole_exact_events
  have same : SamePublic call.clipped.cpu call.cpu := by
    exact ⟨by simp [Invocation.clipped], by simp [Invocation.clipped], rfl, by simp [Invocation.clipped]⟩
  have trace := whole_events_public call.clipped call same
  have held := small.borrowed_accesses call.clipped_permissions
  rw [trace] at held
  have owned : ∀ event ∈ wholeEvents call.cpu,
      CallAccess (scopeAt base call.cpu) (observedAccessEvent event) := by
    simpa [Invocation.clipped, scopeAt, inputRegion, outputRegion, localsRegion] using held
  obtain ⟨out, schedule, cpu, cells⟩ := native.scheduled_owned env owned 0 call.cpu rfl (fun _ _ => rfl)
  have result := result_transport call (returned call.cpu) out cpu cells call.return_abi call.return_facts.1
    call.returned_output call.returned_shared
  exact ⟨out, schedule, result, owned⟩

end Crypto.Ed25519.ScalarReduce.ARM64
