import Proofs.Ed25519ScalarReduce.RISCVResult
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.Ed25519.ScalarReduce.RISCV64
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scopeAt base c.cpu
  have inputEq : inputRegion (view sc c.cpu) = inputRegion c.cpu := by simp [inputRegion, view_register]
  have outputEq : outputRegion (view sc c.cpu) = outputRegion c.cpu := by simp [outputRegion, view_register]
  have stackEq : stackRegion (view sc c.cpu) = stackRegion c.cpu := by simp [stackRegion, view_register]
  refine { cpu := view sc c.cpu, entry := by simpa using c.entry,
           code := ?_, codeValid := c.codeValid, executable := ?_, codeAlign := c.codeAlign,
           pool := ?_, poolWords := ?_, input := ?_, stack := ?_, outputValid := ?_, inputOutput := ?_,
           stackWrite := ?_, outputWrite := ?_, stackInput := ?_, stackOutput := ?_, stackPool := ?_,
           outputPool := ?_, stackCode := ?_, outputCode := ?_, alignedStack := ?_, alignedReturn := ?_,
           inputAligned := ?_, outputAligned := ?_, poolAligned := c.poolAligned }
  · intro t i hi
    have old := c.code t i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (t.address base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact old
  · intro t
    rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact Or.inl (Or.inl ⟨t, caller_region_contains_offset _ (c.codeValid t) _ hi⟩))]
    exact c.executable t
  · refine ⟨c.pool.valid, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inl hp))))]
    exact c.pool.read p hp
  · intro i
    simpa [view, restricted_read64] using c.poolWords i
  · refine ⟨by simpa [inputEq] using c.input.valid, ?_⟩
    intro p hp
    rw [inputEq] at hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inr ⟨hp, fun out => c.inputOutput p ⟨hp,out⟩⟩))))]
    exact c.input.read p hp
  · refine ⟨by simpa [stackEq] using c.stack.valid, ?_⟩
    intro p hp
    rw [stackEq] at hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inr (Or.inl hp)))]
    exact c.stack.read p hp
  · simpa [outputEq] using c.outputValid
  · simpa [inputEq, outputEq] using c.inputOutput
  · intro p hp
    rw [stackEq] at hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from Or.inl hp))]
    exact c.stackWrite p hp
  · intro p hp
    rw [outputEq] at hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have hzero : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from Or.inr hp))]
    exact c.outputWrite p hp
  · simpa [stackEq, inputEq] using c.stackInput
  · simpa [stackEq, outputEq] using c.stackOutput
  · simpa [stackEq] using c.stackPool
  · simpa [outputEq] using c.outputPool
  · simpa [stackEq] using c.stackCode
  · simpa [outputEq] using c.outputCode
  · simpa [view_register] using c.alignedStack
  · simpa [view_register] using c.alignedReturn
  · simpa [inputEq] using c.inputAligned
  · simpa [outputEq] using c.outputAligned

theorem Invocation.clipped_permissions {base : Addr} (c : Invocation base) :
    ScopedPermissions (scopeAt base c.clipped.cpu) c.clipped.cpu.mem := by
  simpa [Invocation.clipped, scopeAt, inputRegion, outputRegion, stackRegion, view_register, view_mem] using
    (restricted_scope (scopeAt base c.cpu) c.cpu.mem)


theorem Invocation.borrowed_trace_ambient {base : Addr} (call : Invocation base) :
    ∀ step ∈ trace call.cpu, ∀ a ∈ step,
      CallAccess (scopeAt base call.cpu) (Crypto.RISCV64.memoryEvent a) := by
  have same : SamePublic call.clipped.cpu call.cpu := by
    exact ⟨by simp [Invocation.clipped, view_register], by simp [Invocation.clipped, view_register],
      by simp [Invocation.clipped, view_register], by simp [Invocation.clipped, view_register]⟩
  have traces := whole_trace_public call.clipped call same
  have held := call.clipped.borrowed_trace call.clipped_permissions
  rw [traces] at held
  simpa [Invocation.clipped, scopeAt, inputRegion, outputRegion, stackRegion, view_register] using held

end Crypto.Ed25519.ScalarReduce.RISCV64
