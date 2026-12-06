import Proofs.BlsFpSqrt.ARMPaired
import Proofs.BlsFp6Mul.RISCVMemoryView

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_scope restricted_read restricted_write)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Classical

private def failureScope (base : Address) (s : State) : BorrowScope where
  shared := (scope base s).protected
  exclusive := (frame s).Contains

private theorem scope_inclusion (base p : Address) (s : State)
    (held : (failureScope base s).protected p) : (scope base s).protected p :=
  held.elim id (fun h => .inr (.inr h))

private theorem narrow_allowed (base : Address) (s : State) :
    ScopedPermissions (scope base s) (restrictMem (failureScope base s) s.mem) := by
  have narrow := restricted_scope (failureScope base s) s.mem
  exact ⟨fun p h => scope_inclusion base p s (narrow.read p h),
    fun p h => scope_inclusion base p s (narrow.exec p h),
    fun p h => .inr (narrow.write p h)⟩

private theorem byte_access {base p : Address} {s : State} (held : (scope base s).protected p) :
    (restrictMem (failureScope base s) s.mem).canRead p 1 = s.mem.canRead p 1 := by
  apply restricted_read
  intro i nonempty
  have hz : i = 0 := by omega
  simpa [hz] using Or.inl held

private theorem stack_access {base p : Address} {s : State} (held : (frame s).Contains p) :
    (restrictMem (failureScope base s) s.mem).canWrite p 1 = s.mem.canWrite p 1 := by
  apply restricted_write
  intro i nonempty
  have hz : i = 0 := by omega
  simpa [hz] using held

private theorem words_equal (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem scope m) p = readWords m p := by
  simp [readWords, restricted_read64]

private theorem code_loaded {base : Address} (c : Invocation base) (i : Image) :
    (imageAt base i).CodeLoaded (restrictMem (failureScope base c.cpu) c.cpu.mem) := by
  rw [codeLoaded_iff]
  obtain ⟨aligned, extent, atByte⟩ := (codeLoaded_iff).mp (c.loaded i)
  refine ⟨aligned, extent, ?_⟩
  intro j near
  let p := (imageAt base i).base + BitVec.ofNat 64 j
  obtain ⟨value, perms, free⟩ := atByte j near
  have executable : (c.cpu.mem.perm p).x = true := by
    change c.cpu.mem.perm p = _ at perms
    rw [perms]
    rfl
  have held : (failureScope base c.cpu).protected p := .inl (c.permissions.execute p executable)
  have same : (restrictMem (failureScope base c.cpu) c.cpu.mem).cells p = c.cpu.mem.cells p := by
    change c.cpu.mem.perm p = _ at perms
    cases old : c.cpu.mem.cells p with
    | none => simp [restrictMem, old]
    | some cell =>
      rcases cell with ⟨perm, byte⟩
      cases perm with
      | none => simp [restrictMem, restrictPerm, old, held]
      | some flags =>
        have exactFlags : flags.rwx = Perm.rx := by simpa [Arm64.Memory.perm, old] using perms
        have readonly : flags.w = false := congrArg Perm.w exactFlags
        cases flags with
        | mk r w x lazy anon =>
          change w = false at readonly
          subst w
          simp [restrictMem, restrictPerm, old, held]
  have result : (restrictMem (failureScope base c.cpu) c.cpu.mem).read8 p = c.cpu.mem.read8 p :=
    restricted_read8 _ _ _
  refine ⟨result.trans value, ?_, ?_⟩
  · change (restrictMem (failureScope base c.cpu) c.cpu.mem).perm p = some Perm.rx
    simpa only [Arm64.Memory.perm, same] using perms
  · change (restrictMem (failureScope base c.cpu) c.cpu.mem).isLazyFree p = false
    simpa only [Arm64.Memory.isLazyFree, same, p] using free

private noncomputable def shadow {base : Address} (c : Invocation base)
    (failed : accepted c.cpu = false) : Invocation base := by
  let restricted := restrictMem (failureScope base c.cpu) c.cpu.mem
  let view := c.cpu.setMem restricted
  have values : inputValue view = inputValue c.cpu := by
    change (readWords restricted (inputArea c.cpu).base).value =
      (readWords c.cpu.mem (inputArea c.cpu).base).value
    rw [words_equal]
  have rejected : accepted view = false := by unfold accepted at *; rwa [values]
  refine { c with
    cpu := view
    loaded := code_loaded c
    permissions := narrow_allowed base c.cpu
    readInput := ?_
    writeOutput := ?_
    readStack := ?_
    writeStack := ?_
    readConstants := ?_
    inputReduced := ?_
    exponentValue := ?_
    oneValue := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  · intro p hit
    change restricted.canRead p 1 = true
    have held : (scope base c.cpu).protected p := by
      by_cases inside : (outputArea c.cpu).Contains p
      · exact .inr (.inl inside)
      · exact .inl (.inr (.inr ⟨hit, inside⟩))
    rw [byte_access held]
    exact c.readInput p hit
  · intro succeeds
    rw [rejected] at succeeds
    cases succeeds
  · intro p hit
    change restricted.canRead p 1 = true
    rw [byte_access (show (scope base c.cpu).protected p from .inr (.inr hit))]
    exact c.readStack p hit
  · intro p hit
    change restricted.canWrite p 1 = true
    rw [stack_access (base := base) (s := c.cpu) hit]
    exact c.writeStack p hit
  · intro p hit
    change restricted.canRead p 1 = true
    rw [byte_access (show (scope base c.cpu).protected p from .inl (.inr (.inl hit)))]
    exact c.readConstants p hit
  · rw [show (readWords view.mem (inputArea view).base).value = inputValue view from rfl, values]
    exact c.inputReduced
  · change (readWords restricted (exponentArea base).base).value = exponent
    rw [words_equal]
    exact c.exponentValue
  · change (readWords restricted (oneArea base).base).value = _
    rw [words_equal]
    exact c.oneValue
  · change readWords restricted (modulusArea base).base = _
    rw [words_equal]
    exact c.modulusValue
  · change restricted.read64 ((modulusArea base).base + 48#64) = _
    rw [restricted_read64]
    exact c.inverseValue

theorem failed_trace {base : Address} (c : Invocation base) (failed : accepted c.cpu = false) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ SerialResult c out ∧
      events.length ≤ instructionBound ∧ ∀ e ∈ events, ∀ p,
        (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p := by
  let narrow := shadow c failed
  have shared : SamePublic c narrow := by
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold accepted inputValue
    change (reference (readWords c.cpu.mem (inputArea c.cpu).base).value).isSome =
      (reference (readWords (restrictMem (failureScope base c.cpu) c.cpu.mem) (inputArea c.cpu).base).value).isSome
    rw [words_equal]
  obtain ⟨out, _, events, count, native, other, result, _⟩ := paired shared
  have policy :=  restricted_scope (failureScope base c.cpu) c.cpu.mem
  have permissions : ScopedPermissions (failureScope base c.cpu) narrow.cpu.mem :=
    ⟨policy.read, policy.exec, policy.write⟩
  have footprint := other.borrowed_accesses permissions
  refine ⟨out, events, native, result, count, ?_⟩
  intro e seen p inOutput writing
  exact c.stackOutput p ⟨(footprint e seen).2.1 p writing, inOutput⟩

end Crypto.BlsFpSqrt.ARM64
