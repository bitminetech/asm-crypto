import Proofs.BlsFp2Sqrt.ARMAccept

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (fromFp fromFp2)
open Crypto.BlsG1Add.ARM64 (boolWord)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure ReadyToWrite {base : Address} (c : Invocation base) (s : State) : Prop where
  perms : OutputRights (acceptStart s)
  inputPtr : (sourceArea (acceptStart s)).base = (slot c.cpu 2).base
  outputPtr : destinationArea (acceptStart s) = outputArea c.cpu
  pc : (acceptStart s).pc = base + 416#64
  swap : (acceptStart s).pstate.z = !realFirst c.cpu

theorem output_setup {base : Address} (c : Invocation base) {s : State}
    (ready : Candidates c s) (h : accepted c.cpu = true) : ReadyToWrite c s := by
  have effect := accept_setup s
  have aim : (sourceArea (acceptStart s)).base = (slot c.cpu 2).base := by
    change (acceptStart s).readReg64 .x13 = _
    rw [effect.source]
    exact ready.next.pointers.address (.work 2)
  have dest : destinationArea (acceptStart s) = outputArea c.cpu := by
    unfold destinationArea
    rw [effect.destination, ready.next.pointers.output]
    rfl
  have area : sourceArea (acceptStart s) = regionSlice (frame c.cpu) 1136 96 := by
    change (⟨(sourceArea (acceptStart s)).base, 96⟩ : Region) = _
    rw [aim]
    rfl
  have valid : (sourceArea (acceptStart s)).Valid := by
    rw [area]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1136 + 96 ≤ 1328; decide)
  have inside (p : Address) (h : (sourceArea (acceptStart s)).Contains p) : (frame c.cpu).Contains p := by
    rw [area] at h
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 1136 + 96 ≤ 1328; decide) p h
  have ptr : (acceptStart s).pc = base + 416#64 := by
    rw [effect.pc, ready.next.pc, BitVec.add_assoc]
    rfl
  have swap : (acceptStart s).pstate.z = !realFirst c.cpu := by
    rw [effect.orientation, ready.orient]
    change (boolWord (realFirst c.cpu) == 0#64) = !realFirst c.cpu
    cases realFirst c.cpu <;> rfl
  refine ⟨⟨valid, dest.symm ▸ c.outputValid, ?_, ?_, ?_⟩, aim, dest, ptr, swap⟩
  · intro p hit
    exact c.stackOutput p ⟨inside p hit.2, dest ▸ hit.1⟩
  · intro (b : Bool) (i : Fin 6)
    change (acceptStart s).mem.canRead (sourceWordAddress (acceptStart s) b i.val) 8 = true
    rw [effect.memory]
    exact caller_region_read _ _ valid (fun p hit => ready.next.context.read p
      (c.readStack p (inside p hit))) _ _ (by
        change (8 * Fin.val i + _ + 8 : Nat) ≤ 96
        split <;> have := i.isLt <;> omega)
  · intro (b : Bool) (i : Fin 6)
    change (acceptStart s).mem.canWrite (outputWordAddress (acceptStart s) b i.val) 8 = true
    rw [effect.memory]
    unfold outputWordAddress
    rw [dest]
    exact caller_region_write _ _ c.outputValid
      (fun p hit => ready.next.context.write p (c.writeOutput h p hit)) _ _ (by
        change (8 * Fin.val i + _ + 8 : Nat) ≤ 96
        cases b <;> simp <;> omega)

def selectedResult (s : State) := fromFp2 (orientedRoot (delta s) (realCandidate s) (imaginaryCandidate s))

theorem output_value {base : Address} (c : Invocation base) {s : State}
    (ready : Candidates c s) (setup : ReadyToWrite c s) (ran : OutputRun (acceptStart s) (acceptWritten s) 6) :
    (readFp2 (acceptWritten s).mem (outputArea c.cpu).base).values = selectedResult c.cpu := by
  have wordPair := written_coefficients setup.perms
  rw [setup.outputPtr] at wordPair
  change (readFp2 (acceptWritten s).mem (outputArea c.cpu).base).values = _
  rw [ran.memory, wordPair]
  change ((selectedValue (acceptStart s) false).value,
    (selectedValue (acceptStart s) true).value) = selectedResult c.cpu
  have other : (slot c.cpu 2).base + 48#64 = (slot c.cpu 3).base := by
    change c.cpu.sp - 1328#64 + 1136#64 + 48#64 =
      c.cpu.sp - 1328#64 + 1184#64
    rw [BitVec.add_assoc]
    rfl
  have shifted (b : Bool) :
      (selectedValue (acceptStart s) b).value =
      (if ((!realFirst c.cpu) == b) then workValue c.cpu s 2 else workValue c.cpu s 3) := by
    unfold selectedValue
    rw [setup.inputPtr, setup.swap, (accept_setup s).memory]
    generalize ((!realFirst c.cpu) == b) = flag
    cases flag
    · change (readWords s.mem ((slot c.cpu 2).base + 48#64)).value = workValue c.cpu s 3
      exact congrArg (fun p => (readWords s.mem p).value) other
    · change (readWords s.mem ((slot c.cpu 2).base + 0#64)).value = workValue c.cpu s 2
      rw [BitVec.add_zero]
      rfl
  rw [shifted false, shifted true, ready.real, ready.imag]
  have choice : selectedResult c.cpu =
      if realFirst c.cpu then (fromFp (realCandidate c.cpu), fromFp (imaginaryCandidate c.cpu))
      else (fromFp (imaginaryCandidate c.cpu), fromFp (realCandidate c.cpu)) := by
    unfold selectedResult orientedRoot
    change fromFp2 (if realFirst c.cpu then _ else _) = _
    cases realFirst c.cpu <;> rfl
  rw [choice]
  generalize realFirst c.cpu = flag
  cases flag <;> rfl

end Crypto.BlsFp2Sqrt.ARM64
