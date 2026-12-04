import Proofs.BlsG1Neg.ARM64Callee

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word writeWords_outside writeWords_canRead read64_eq_of_cells savedRegister)

def afterFp (s : Arm64.State) : Arm64.State := runDecoded Crypto.BlsFpNeg.ARM64.program (called s)

def yValue (s : Arm64.State) : Words := negateWords (readWords s.mem (coordinate (inputAddress s) 1))

def complete (s : Arm64.State) : Arm64.State := runDecoded afterCall (afterFp s)

structure FpReturned {base : Word} (c : Invocation base) : Prop where
  memory : (afterFp c.cpu).mem = Crypto.BlsFpNeg.ARM64.writeWords (prepared c.cpu).mem
    (coordinate (outputAddress c.cpu) 1) (yValue c.cpu)
  reference : Crypto.BlsFpNeg.Result (readWords c.cpu.mem (coordinate (inputAddress c.cpu) 1)).bytes (yValue c.cpu).bytes
  live : (afterFp c.cpu).status = .Running
  pc : (afterFp c.cpu).pc = base + 112#64
  sp : (afterFp c.cpu).sp = (frameRegion c.cpu).base

theorem fp_returned {base : Word} (c : Invocation base) (ready : CalleeReady c) : FpReturned c := by
  obtain ⟨memory, pc, sp, live, reference⟩ := Crypto.BlsFpNeg.ARM64.serial (called c.cpu) ready.operands ready.canonical
  change (afterFp c.cpu).mem = _ at memory
  rw [ready.input, ready.destination, ready.memory] at memory
  rw [ready.input] at reference
  exact ⟨memory, reference, live.trans ready.live, pc.trans ready.link, sp.trans ready.sp⟩

private theorem stack_contents {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c)
    (p : Word) (inside : (frameRegion c.cpu).Contains p) :
    (afterFp c.cpu).mem.cells p = (frameMem c.cpu 96#64).cells p := by
  have other i : ¬(coordinateRegion (outputAddress c.cpu) i).Contains p :=
    fun wrote => c.frameOutput p ⟨inside, coordinate_inside c.outputValid i wrote⟩
  rw [returned.memory, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 1) _ (other 1)),
    start.memory, start.secondMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 2) _ (other 2)),
    start.firstMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 0) _ (other 0))]

theorem frame_saved {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c)
    (i : Fin 12) :
    (afterFp c.cpu).mem.read64 ((afterFp c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  rw [returned.sp]
  have agrees :
      (afterFp c.cpu).mem.read64 ((frameRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((frameRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply stack_contents start returned
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.frameValid _ (by have hi := i.isLt; have hj := j.isLt; change 8 * i.val + j.val < 96; omega)
  rw [agrees, frameRegion, frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

theorem frame_readable {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c)
    (i : Fin 12) : (afterFp c.cpu).mem.canRead ((afterFp c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [returned.sp, returned.memory, Crypto.BlsFpNeg.ARM64.writeWords]
  exact writeWords_canRead _ _ _ _ _ _ (start.readable (c.frame_reads i))

structure SerialResult {base : Word} (c : Invocation base) : Prop where
  status : (complete c.cpu).readReg64 .x0 = 0#64
  link : (complete c.cpu).pc = c.cpu.readReg64 .lr
  sp : (complete c.cpu).sp = c.cpu.sp
  live : (complete c.cpu).status = .Running
  memory : (complete c.cpu).mem = (afterFp c.cpu).mem
  saved : ∀ i : Fin 12, (complete c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

theorem serial_frame {base : Word} {c : Invocation base} (start : Prepared c) (returned : FpReturned c) :
    SerialResult c := by
  have aligned : (afterFp c.cpu).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [returned.sp]
    change (c.cpu.sp - 96#64 &&& 15#64 == 0#64) = true
    simp [c.frameAligned]
  obtain ⟨status, link, sp, live, memory, saved⟩ := exit_effect c.cpu (afterFp c.cpu) returned.sp aligned
    (frame_readable start returned) (frame_saved start returned)
  exact ⟨status, link, sp, live.trans returned.live, memory, saved⟩

end Crypto.BlsG1Neg.ARM64
