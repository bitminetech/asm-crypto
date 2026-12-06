import Proofs.BlsFpSqrt.RISCVPaired

namespace Crypto.BlsFpSqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view restricted_read8 restricted_read64 restricted_read
  restricted_write restricted_exec restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private def stackScope (base : Addr) (s : CPU) : BorrowScope :=
  ⟨(scope base s).protected, (frame s).Contains⟩

private theorem stack_protected {base : Addr} {s : CPU} (p : Addr)
    (held : (stackScope base s).protected p) : (scope base s).protected p :=
  held.elim id (fun h => .inr (.inr h))

private theorem one_read {base : Addr} (c : Invocation base) (p : Addr) (inside : (scope base c.cpu).protected p)
    (allows : c.cpu.mem.canRead p 1 = true) :
    (restrictMem (stackScope base c.cpu) c.cpu.mem).canRead p 1 = true := by
  have each : ∀ i < 1, (stackScope base c.cpu).protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact .inl inside
  rw [restricted_read each]
  exact allows

private theorem input_held {base : Addr} (c : Invocation base) (p : Addr) (h : (inputArea c.cpu).Contains p) :
    (scope base c.cpu).protected p := by
  by_cases aliased : (outputArea c.cpu).Contains p
  · exact .inr (.inl aliased)
  · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨h, aliased⟩)))))

private theorem stack_write {base : Addr} (c : Invocation base) (p : Addr) (inside : (frame c.cpu).Contains p) :
    (restrictMem (stackScope base c.cpu) c.cpu.mem).canWrite p 1 = true := by
  have each : ∀ i < 1, (stackScope base c.cpu).exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact inside
  rw [restricted_write each]
  exact c.stackWrite p inside

private theorem copy_image {base : Addr} (c : Invocation base) (i : Image) :
    loaded i.bytes (i.address base) (view (stackScope base c.cpu) c.cpu) := by
  intro j fits
  change UInt8.ofBitVec ((restrictMem (stackScope base c.cpu) c.cpu.mem).read8 _) = _
  rw [restricted_read8]
  exact c.image i j fits

private theorem copy_place {base : Addr} (c : Invocation base) (i : Image) :
    ChunkCodePlacement i.bytes (i.address base) (view (stackScope base c.cpu) c.cpu).mem := by
  have old := c.imagePlacement i
  have held : ∀ j < byteLength i.bytes + 2,
      (stackScope base c.cpu).protected (i.address base + BitVec.ofNat 64 j) := by
    intro j fits
    exact .inl (.inl (.inl ⟨i, caller_region_contains_offset (imageArea base i) old.window.noWrap j fits⟩))
  refine ⟨old.window, ?_, old.packed⟩
  change (restrictMem (stackScope base c.cpu) c.cpu.mem).canExec _ _ = true
  rw [restricted_exec held]
  exact old.executable

private theorem copy_power {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Code (calleeBase base 0) (view (stackScope base c.cpu) c.cpu) := by
  intro j fits
  change UInt8.ofBitVec ((restrictMem (stackScope base c.cpu) c.cpu.mem).read8 _) = _
  rw [restricted_read8]
  exact c.powerImage j fits

private theorem copy_power_place {base : Addr} (c : Invocation base) :
    ChunkCodePlacement Crypto.BlsFpPow.riscvInstructions (calleeBase base 0) (view (stackScope base c.cpu) c.cpu).mem := by
  have old := c.powerPlacement
  have held : ∀ j < byteLength Crypto.BlsFpPow.riscvInstructions + 2,
      (stackScope base c.cpu).protected (calleeBase base 0 + BitVec.ofNat 64 j) := by
    intro j fits
    exact .inl (.inl (.inr (.inl (caller_region_contains_offset (powerArea base) old.window.noWrap j fits))))
  refine ⟨old.window, ?_, old.packed⟩
  change (restrictMem (stackScope base c.cpu) c.cpu.mem).canExec _ _ = true
  rw [restricted_exec held]
  exact old.executable

private theorem shadow_input {base : Addr} (c : Invocation base) :
    inputValue (view (stackScope base c.cpu) c.cpu) = inputValue c.cpu := by
  unfold inputValue
  change (Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem (stackScope base c.cpu) c.cpu.mem)
    (inputArea c.cpu).base).value = _
  rw [keeps_values]

private theorem shadow_status {base : Addr} (c : Invocation base) :
    accepted (view (stackScope base c.cpu) c.cpu) = accepted c.cpu := by
  unfold accepted
  rw [shadow_input c]

private noncomputable def failedInvocation {base : Addr} (c : Invocation base) (failure : accepted c.cpu = false) :
    Invocation base :=
  { c with
    cpu := view (stackScope base c.cpu) c.cpu
    image := copy_image c
    imagePlacement := copy_place c
    powerImage := copy_power c
    powerPlacement := copy_power_place c
    inputRead := fun p h => one_read c p (input_held c p h) (c.inputRead p h)
    stackRead := fun p h => one_read c p (.inr (.inr h)) (c.stackRead p h)
    stackWrite := stack_write c
    outputWrite := by
      intro h p inside
      rw [shadow_status c, failure] at h
      contradiction
    exponentRead := fun p h => one_read c p (.inl (.inr (.inr (.inl h)))) (c.exponentRead p h)
    oneRead := fun p h => one_read c p (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.oneRead p h)
    poolRead := fun p h => one_read c p (.inl (.inr (.inr (.inr (.inl h))))) (c.poolRead p h)
    exponentMatch := by change (Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem _ _) _).value = _; rw [keeps_values]; exact c.exponentMatch
    oneMatch := by change (Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem _ _) _).value = _; rw [keeps_values]; exact c.oneMatch
    poolMatch := by change Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem _ _) _ = _; rw [keeps_values]; exact c.poolMatch
    inverseMatch := by change (restrictMem _ _).read64 _ = _; rw [restricted_read64]; exact c.inverseMatch
    inputReduced := (shadow_input c).symm ▸ c.inputReduced
    permissions := by
      have own := restricted_scope (stackScope base c.cpu) c.cpu.mem
      exact ⟨fun p h => stack_protected p (own.read p h), fun p h => stack_protected p (own.exec p h),
        fun p h => .inr (own.write p h)⟩ }

set_option maxHeartbeats 3500000 in
theorem failure_paired {base : Addr} (c : Invocation base) (fail : accepted c.cpu = false) :
    ∃ out events, events.length ≤ instructionBound ∧ Native base c.cpu events out ∧ SerialResult c out ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  let alternate := failedInvocation c fail
  have known : SamePublic c alternate := ⟨rfl, rfl, rfl, rfl, (shadow_status c).symm⟩
  obtain ⟨out, other, events, count, actual, shadow, result, _, platform, _⟩ := paired known
  refine ⟨out, events, count, actual, result, platform, ?_⟩
  intro e member a belongs p output wrote
  have bounds := shadow.borrowed (restricted_scope (stackScope base c.cpu) c.cpu.mem) e member a belongs
  exact c.stackOutput p ⟨bounds.2.1 p wrote, output⟩

end Crypto.BlsFpSqrt.RISCV64
