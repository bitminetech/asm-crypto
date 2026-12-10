import Proofs.BlsFpInverse.ARMStandardPowered
import Proofs.BlsFp12Mul.ARMReadability
import Proofs.BlsFpSqrt.ARMReturn
import Proofs.BlsG1Neg.ARM64Layout

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSqrt.ARM64 (reported setStatus status_effect)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64
  (frameMem savedRegister restored_register restoreCode restoreState return_code read64_eq_of_cells writeWords_word)
open Crypto.Poly1305.ARM64 (Replay run_append)

def returned (s : State) : State := restoreState (reported s 0) 96#64

theorem exit_shape : exit = [setStatus 0] ++ restoreCode 96#64 := by decide +kernel

theorem saved_address {base : Address} {c : Invocation base} {s : State}
    (result : Powered c s) : s.sp = (savedArea c.cpu).base :=
  result.stack.trans (saved_base c.cpu).symm

private theorem keep_readable {base : Address} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Address) (width : Nat)
    (read : s.mem.canRead p width = true) : t.mem.canRead p width = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep localCode => exact Crypto.BlsFp12Mul.ARM64.local_readable _ localCode _ p width read
    | call => exact read
    | pure pureCode => rwa [pureCode.keepsMemory]

theorem saved_readable {base : Address} {c : Invocation base} {s : State}
    (value : Powered c s) {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events s) :
    s.spAligned = true ∧
      ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  constructor
  · change (s.sp &&& 15#64 == 0#64) = true
    rw [value.stack, (entry_grants c).savedAligned]
    rfl
  · intro i
    rw [saved_address value]
    apply keep_readable walk
    exact caller_region_read _ _ (saved_valid c)
      (fun p hit => c.readStack p (saved_inside c hit)) _ _ (by
        have hi := i.isLt
        change 8 * i.val + 8 ≤ 96
        omega)

theorem saved_word {base : Address} {c : Invocation base} {s : State}
    (value : Powered c s) (i : Fin 12) :
    s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  rw [saved_address value]
  have untouched : (savedArea c.cpu).Disjoint (childFrame c.cpu) := by
    intro addr both
    exact regionSlices_disjoint (frame c.cpu) 0 944 944 96 c.stackValid
      (by decide) (by change 944 + 96 ≤ 1040; decide) addr ⟨both.2, both.1⟩
  let p := (savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)
  have same : s.mem.read64 p = (frameMem c.cpu 96#64).read64 p := by
    apply read64_eq_of_cells
    intro j
    have held : (savedArea c.cpu).Contains (p + BitVec.ofNat 64 j.val) := by
      dsimp only [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ (saved_valid c)
      have hi := i.isLt
      have hj := j.isLt
      change 8 * i.val + j.val < 96
      omega
    exact (value.frame _ (fun hit => untouched _ ⟨held, hit⟩)
      (fun hit => c.stackOutput _ ⟨saved_inside c held, hit⟩)).trans
      (congrArg (fun m : Arm64.Memory => m.cells (p + BitVec.ofNat 64 j.val)) (power_entry c.cpu c.pc).memory)
  rw [same]
  unfold p frameMem
  rw [saved_base]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

structure SerialResult {base : Address} (c : Invocation base) (out : State) : Prop where
  value : (readWords out.mem (outputArea c.cpu).base).value = inverseValue c.cpu
  code : out.readReg64 .x0 = 0#64
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  live : out.status = .Running

theorem serial_result {base : Address} {c : Invocation base} {s : State}
    (value : Powered c s) : SerialResult c (returned s) := by
  refine ⟨value.value, rfl, saved_word value 1, ?_, ?_, ?_, value.live⟩
  · change s.sp + 96#64 = c.cpu.sp
    rw [value.stack, BitVec.sub_add_cancel]
  · intro i
    rw [returned, restored_register]
    exact saved_word value i
  · intro p noStack noOutput
    exact (value.frame p (fun hit => noStack (child_inside c hit)) noOutput).trans
      (frame_outside c p (fun hit => noStack (saved_inside c hit)))

theorem return_path {base : Address} {c : Invocation base} {s : State}
    (value : Powered c s) {events : List InstructionObservation}
    (walk : LinkedExecution (imageAt base) c.cpu events s) :
    ∃ trace, Replay (imageAt base .inverse) s exit trace (returned s) ∧
      LinkedExecution (imageAt base) s trace (returned s) := by
  obtain ⟨aligned, reads⟩ := saved_readable value walk
  have effect : runDecoded exit s = returned s := by
    rw [exit_shape, run_append, status_effect]
    exact return_code (reported s 0) _ aligned reads
  have live : (runDecoded exit s).status = .Running := by
    rw [effect]
    exact value.live
  obtain ⟨trace, replay, path⟩ := wrapper_fragment exit_checked value.pc
    (walk.keeps_code (c.loaded .inverse)) live
  rw [effect] at replay path
  exact ⟨trace, replay, path⟩

end Crypto.BlsFpInverse.ARM64.Standard
