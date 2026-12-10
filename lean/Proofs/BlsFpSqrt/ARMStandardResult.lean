import Proofs.BlsFpSqrt.ARMStandardBody
import Proofs.BlsFpSqrt.ARMFinish

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Neg.ARM64 (WordGrants)
open Crypto.HMACSHA256.ARM64
  (frameMem savedRegister restored_register restoreState read64_eq_of_cells writeWords_word writeWords_outside)

open Crypto.HMACSHA256.ARM64 (writeWords)

theorem copied_words (m : Arm64.Memory) (src dst : Address) :
    readWords (writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 6) dst = readWords m src := by
  have copied (i : Fin 6) :=
    writeWords_word m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6 i.val i.isLt (by decide)
  unfold readWords
  have h0 := copied 0
  change (writeWords m dst _ 6).read64 (dst + 0#64) = m.read64 (src + 0#64) at h0
  rw [BitVec.add_zero, BitVec.add_zero] at h0
  have h1 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 8) = m.read64 (src + 8) := copied 1
  have h2 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 16) = m.read64 (src + 16) := copied 2
  have h3 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 24) = m.read64 (src + 24) := copied 3
  have h4 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 32) = m.read64 (src + 32) := copied 4
  have h5 : (writeWords m dst (fun n => m.read64 (src + BitVec.ofNat 64 (8 * n))) 6).read64
      (dst + 40) = m.read64 (src + 40) := copied 5
  rw [h0, h1, h2, h3, h4, h5]


private theorem release_at {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s) :
    s.sp + 96#64 = (savedArea c.cpu).base := by
  rw [b.stack, candidateAt, saved_base]
  bv_omega

theorem readable_saved {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ReturnGrants s := by
  refine ⟨?_, ?_⟩
  · rw [release_at b, saved_base]
    exact (entry_grants c).savedAligned
  · intro i
    rw [release_at b]
    apply keep_readable walk
    have bytes (p : Address) (hit : (savedArea c.cpu).Contains p) := c.readStack p (saved_inside c hit)
    exact caller_region_read _ _ (saved_valid c) bytes _ _ (by have := i.isLt; change _ ≤ 96; omega)

theorem copy_windows {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s) :
    (⟨s.sp, 48⟩ : Region).Valid ∧ (⟨s.readReg64 .x19, 48⟩ : Region).Valid ∧
      (⟨s.sp, 48⟩ : Region).Disjoint ⟨s.readReg64 .x19, 48⟩ := by
  have src : (⟨s.sp, 48⟩ : Region) = candidateArea c.cpu := by
    rw [b.stack, ← candidate_base]
    rfl
  have dst : (⟨s.readReg64 .x19, 48⟩ : Region) = outputArea c.cpu := by
    rw [b.destination]
    rfl
  rw [src, dst]
  exact ⟨(stack_subset c 944 48 (by decide)).1, c.outputValid,
    fun p h => c.stackOutput p ⟨candidate_inside c h.1, h.2⟩⟩

theorem copy_grants {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s)
    (successful : accepted c.cpu = true)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events s) :
    WordGrants s.mem s.sp (s.readReg64 .x19) 6 := by
  intro i within
  rw [b.stack, ← candidate_base, b.destination]
  constructor
  · apply keep_readable walk
    exact caller_region_read _ _ (stack_subset c 944 48 (by decide)).1
      (fun p hit => c.readStack p (candidate_inside c hit)) _ _ (by change _ ≤ 48; omega)
  · apply keep_writable walk
    exact caller_region_write _ _ c.outputValid c.writeOutput _ _ (by change _ ≤ 48; omega)

private theorem saved_word {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s)
    (ok : Bool) (i : Fin 12) :
    (resultState s ok).mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  let addr := (savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)
  have contents : (resultState s ok).mem.read64 addr = (frameMem c.cpu 96#64).read64 addr := by
    apply read64_eq_of_cells
    intro j
    have hit : (savedArea c.cpu).Contains (addr + BitVec.ofNat 64 j.val) := by
      dsimp only [addr]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saved_valid c)
      have hi := i.isLt
      have hj := j.isLt
      change 8 * i.val + j.val < 96
      omega
    cases ok
    · rw [failure_memory]
      exact b.saved _ hit
    · obtain ⟨src, dst, separate⟩ := copy_windows b
      rw [success_memory s src dst separate, b.destination]
      have apart := caller_outside_delta (outputArea c.cpu) c.outputValid _
        (fun bad => c.stackOutput _ ⟨saved_inside c hit, bad⟩)
      exact (writeWords_outside _ _ _ _ _ apart).trans (b.saved _ hit)
  change _ = _ at contents
  rw [contents]
  unfold addr frameMem
  rw [saved_base]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

private theorem return_stack_address {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s)
    (ok : Bool) :
    (released (reported (if ok then copied s else s) (if ok then 0 else 10))).sp = (savedArea c.cpu).base := by
  cases ok
  · change s.sp + 96#64 = _
    exact release_at b
  · change (copied s).sp + 96#64 = _
    rw [copy_stack]
    exact release_at b

private theorem return_register {base : Address} {c : Invocation base} {s : State}
    (b : BodyResult c s) (ok : Bool) (i : Fin 12) :
    (resultState s ok).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  unfold resultState epilogue
  rw [restored_register, return_stack_address b]
  exact saved_word b ok i

private theorem return_pc {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s)
    (ok : Bool) : (resultState s ok).pc = c.cpu.readReg64 .lr := by
  have saved := saved_word b ok 1
  unfold resultState epilogue restoreState
  change (resultState s ok).mem.read64
    ((released (reported (if ok then copied s else s) (if ok then 0 else 10))).sp + 8#64) = _
  rw [return_stack_address b]
  exact saved

private theorem expected_result {base : Address} (c : Invocation base) :
    reference (inputValue c.cpu) =
      if squareValue c.cpu = inputValue c.cpu then some (candidateValue c.cpu) else none :=
  reference_of_candidate _ c.inputReduced

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : ∀ n, reference (inputValue c.cpu) = some n →
    (readWords out.mem (outputArea c.cpu).base).value = n
  failure : reference (inputValue c.cpu) = none →
    ∀ p, (outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  code : out.readReg64 .x0 = BitVec.ofNat 64 (status (reference (inputValue c.cpu)))
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running

attribute [local irreducible] candidateValue squareValue inputValue

private theorem successful_value {base : Address} {c : Invocation base} {s : State}
    (b : BodyResult c s) (n : Nat) (yes : reference (inputValue c.cpu) = some n) :
    (readWords (resultState s (accepted c.cpu)).mem (outputArea c.cpu).base).value = n := by
  have succeeds : accepted c.cpu = true := by unfold accepted; rw [yes]; rfl
  have value : n = candidateValue c.cpu := by
    rw [expected_result c] at yes
    by_cases square : squareValue c.cpu = inputValue c.cpu
    · rw [if_pos square] at yes
      exact (Option.some.inj yes).symm
    · rw [if_neg square] at yes
      cases yes
  obtain ⟨src, dst, apart⟩ := copy_windows b
  rw [succeeds, success_memory _ src dst apart, b.destination, copied_words, b.stack, ← candidate_base, b.value, value]

private theorem failed_value {base : Address} {c : Invocation base} {s : State}
    (b : BodyResult c s) (no : reference (inputValue c.cpu) = none) (p : Address)
    (inOutput : (outputArea c.cpu).Contains p) :
    (resultState s (accepted c.cpu)).mem.cells p = c.cpu.mem.cells p := by
  have fails : accepted c.cpu = false := by unfold accepted; rw [no]; rfl
  rw [fails, failure_memory]
  exact b.unchanged p (fun hit => c.stackOutput p ⟨hit, inOutput⟩)

private theorem result_code (initial s : State) :
    (resultState s (accepted initial)).readReg64 .x0 =
      BitVec.ofNat 64 (status (reference (inputValue initial))) := by
  rw [final_status]
  unfold status
  change (if accepted initial then 0#64 else 10#64) =
    BitVec.ofNat 64 (if accepted initial then 0 else 10)
  cases accepted initial <;> rfl

private theorem unchanged_result {base : Address} {c : Invocation base} {s : State}
    (b : BodyResult c s) (p : Address) (noStack : ¬(frame c.cpu).Contains p)
    (noOutput : ¬(outputArea c.cpu).Contains p) :
    (resultState s (accepted c.cpu)).mem.cells p = c.cpu.mem.cells p := by
  cases state : accepted c.cpu
  · rw [failure_memory]
    exact b.unchanged p noStack
  · obtain ⟨src, dst, apart⟩ := copy_windows b
    rw [success_memory _ src dst apart, b.destination]
    have delta := caller_outside_delta _ c.outputValid p noOutput
    exact (writeWords_outside _ _ _ _ _ delta).trans (b.unchanged p noStack)

theorem serial_result {base : Address} {c : Invocation base} {s : State} (b : BodyResult c s) :
    SerialResult c (resultState s (accepted c.cpu)) := by
  refine ⟨successful_value b, failed_value b, result_code _ _, return_pc b _, ?_,
    return_register b _, unchanged_result b, (final_running _ _).trans b.live⟩
  rw [final_stack, b.stack, candidateAt, BitVec.sub_add_cancel]

theorem serial {base : Address} (c : Invocation base) :
    ∃ out trace, LinkedExecution (imageAt base) c.cpu trace out ∧ SerialResult c out := by
  obtain ⟨s, front, walk, finished⟩ := body c
  let ok := accepted c.cpu
  have canonical := readable_saved finished walk
  have taken : ∃ trace, LinkedExecution (imageAt base) s trace (resultState s ok) := by
    cases status : ok
    · have actual := failed_path s canonical
      have active : (runDecoded failure s).status = .Running := by
        rw [actual, final_running]; exact finished.live
      have site : s.pc = base + BitVec.ofNat 64 232 := by simpa [show accepted c.cpu = ok from rfl, status] using finished.pc
      obtain ⟨events, _, done⟩ := wrapper_fragment fragments_checked.2.2.2.2 site (walk.keeps_code (c.loaded .sqrt)) active
      rw [actual] at done
      exact ⟨events, done⟩
    · obtain ⟨src, dst, apart⟩ := copy_windows finished
      have actual := successful_path s (copy_grants finished status walk) (success_grants s canonical src dst apart)
      have active : (runDecoded success s).status = .Running := by
        rw [actual, final_running]; exact finished.live
      have site : s.pc = base + BitVec.ofNat 64 164 := by simpa [show accepted c.cpu = ok from rfl, status] using finished.pc
      obtain ⟨events, _, done⟩ := wrapper_fragment fragments_checked.2.2.2.1 site (walk.keeps_code (c.loaded .sqrt)) active
      rw [actual] at done
      exact ⟨events, done⟩
  obtain ⟨events, done⟩ := taken
  exact ⟨resultState s ok, _, walk.append done, serial_result finished⟩

end Crypto.BlsFpSqrt.ARM64.Standard
