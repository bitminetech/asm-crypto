import Proofs.BlsG2Neg.ARM64Callee

namespace Crypto.BlsG2Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg (negateCoefficients coefficients_reference)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word writeWords_outside writeWords_canRead read64_eq_of_cells savedRegister)

def afterFp2 (s : Arm64.State) : Arm64.State := Crypto.BlsFp2NegStandard.ARM64.execute (called s)

def yValue (s : Arm64.State) : Coefficients :=
  negateCoefficients (readCoefficients s.mem (coordinate (inputAddress s) 1))

def writeCoordinate (m : Arm64.Memory) (p : Word) (words : Coefficients) : Arm64.Memory :=
  Crypto.BlsFpNeg.ARM64.writeWords (Crypto.BlsFpNeg.ARM64.writeWords m p words.c0) (p + 48#64) words.c1

def complete (s : Arm64.State) : Arm64.State := runDecoded afterCall (afterFp2 s)

structure Fp2Returned {base : Word} (c : Invocation base) : Prop where
  memory : (afterFp2 c.cpu).mem = writeCoordinate (prepared c.cpu).mem (coordinate (outputAddress c.cpu) 1) (yValue c.cpu)
  reference : (yValue c.cpu).values = Crypto.BlsFp2Neg.reference
    (readCoefficients c.cpu.mem (coordinate (inputAddress c.cpu) 1)).bytes
  live : (afterFp2 c.cpu).status = .Running
  pc : (afterFp2 c.cpu).pc = base + 160#64
  sp : (afterFp2 c.cpu).sp = (frameRegion c.cpu).base
  status : (afterFp2 c.cpu).readReg64 .x0 = 0#64

theorem fp2_returned {base : Word} (c : Invocation base) (ready : CalleeReady c) : Fp2Returned c := by
  obtain ⟨memory, pc, sp, live, status⟩ := Crypto.BlsFp2NegStandard.ARM64.serial (called c.cpu) ready.live ready.low ready.high
  change (afterFp2 c.cpu).mem = writeCoordinate (called c.cpu).mem ((called c.cpu).readReg64 .x1)
    (negateCoefficients (readCoefficients (called c.cpu).mem ((called c.cpu).readReg64 .x0))) at memory
  have input : readCoefficients (called c.cpu).mem ((called c.cpu).readReg64 .x0) =
      readCoefficients c.cpu.mem (coordinate (inputAddress c.cpu) 1) := ready.input
  rw [input, ready.destination, ready.memory] at memory
  exact ⟨memory, coefficients_reference _ c.canonicalY, live.trans ready.live, pc.trans ready.link, sp.trans ready.sp, status⟩

theorem writeCoordinate_outside {m : Arm64.Memory} {p addr : Word} (words : Coefficients)
    (valid : (Region.mk p 96).Valid) (outside : ¬(Region.mk p 96).Contains addr) :
    (writeCoordinate m p words).cells addr = m.cells addr := by
  have loValid : (Region.mk p 48).Valid := by
    change p.toNat + 48 ≤ 2 ^ 64
    change p.toNat + 96 ≤ 2 ^ 64 at valid
    omega
  have highAddress : (p + 48#64).toNat = p.toNat + 48 := by
    change p.toNat + 96 ≤ 2 ^ 64 at valid
    rw [BitVec.toNat_add, show (48#64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by omega : p.toNat + 48 < 2 ^ 64)]
  have hiValid : (Region.mk (p + 48#64) 48).Valid := by
    change (p + 48#64).toNat + 48 ≤ 2 ^ 64
    rw [highAddress]
    exact valid
  have lo := caller_outside_delta _ loValid addr (fun h => outside (by
    change p.toNat ≤ addr.toNat ∧ addr.toNat < p.toNat + 96
    change p.toNat ≤ addr.toNat ∧ addr.toNat < p.toNat + 48 at h
    omega))
  have hi := caller_outside_delta _ hiValid addr (fun h => outside (by
    change p.toNat ≤ addr.toNat ∧ addr.toNat < p.toNat + 96
    change (p + 48#64).toNat ≤ addr.toNat ∧ addr.toNat < (p + 48#64).toNat + 48 at h
    rw [highAddress] at h
    omega))
  unfold writeCoordinate Crypto.BlsFpNeg.ARM64.writeWords
  rw [writeWords_outside _ _ _ _ _ hi, writeWords_outside _ _ _ _ _ lo]

private theorem stack_contents {base : Word} {c : Invocation base} (start : Prepared c) (returned : Fp2Returned c)
    (p : Word) (inside : (frameRegion c.cpu).Contains p) :
    (afterFp2 c.cpu).mem.cells p = (frameMem c.cpu 96#64).cells p := by
  have other i : ¬(coordinateRegion (outputAddress c.cpu) i).Contains p :=
    fun wrote => c.frameOutput p ⟨inside, coordinate_inside c.outputValid i wrote⟩
  rw [returned.memory, writeCoordinate_outside _ (coordinate_valid c.outputValid 1) (other 1),
    start.memory, start.secondMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 2) _ (other 2)),
    start.firstMemory, copyCoordinateWords,
    writeWords_outside _ _ _ _ _ (caller_outside_delta _ (coordinate_valid c.outputValid 0) _ (other 0))]

theorem frame_saved {base : Word} {c : Invocation base} (start : Prepared c) (returned : Fp2Returned c)
    (i : Fin 12) :
    (afterFp2 c.cpu).mem.read64 ((afterFp2 c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  rw [returned.sp]
  have agrees :
      (afterFp2 c.cpu).mem.read64 ((frameRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((frameRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply stack_contents start returned
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.frameValid _ (by have hi := i.isLt; have hj := j.isLt; change 8 * i.val + j.val < 96; omega)
  rw [agrees, frameRegion, frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

theorem frame_readable {base : Word} {c : Invocation base} (start : Prepared c) (returned : Fp2Returned c)
    (i : Fin 12) : (afterFp2 c.cpu).mem.canRead ((afterFp2 c.cpu).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [returned.sp, returned.memory, writeCoordinate, Crypto.BlsFpNeg.ARM64.writeWords]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (start.readable (c.frame_reads i)))

structure SerialResult {base : Word} (c : Invocation base) : Prop where
  link : (complete c.cpu).pc = c.cpu.readReg64 .lr
  sp : (complete c.cpu).sp = c.cpu.sp
  live : (complete c.cpu).status = .Running
  memory : (complete c.cpu).mem = (afterFp2 c.cpu).mem
  saved : ∀ i : Fin 12, (complete c.cpu).readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)

theorem complete_restore (s : Arm64.State) (aligned : (afterFp2 s).spAligned = true)
    (read : ∀ i : Fin 12, (afterFp2 s).mem.canRead ((afterFp2 s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    complete s = restoreState (afterFp2 s) 96#64 :=
  return_code _ _ aligned read

private theorem restore_live (s : Arm64.State) : (restoreState s 96#64).status = s.status := rfl
private theorem restore_memory (s : Arm64.State) : (restoreState s 96#64).mem = s.mem := rfl

attribute [local irreducible] afterFp2 complete

set_option maxRecDepth 8192 in
theorem serial_frame {base : Word} {c : Invocation base} (start : Prepared c) (returned : Fp2Returned c) :
    SerialResult c := by
  have aligned : (afterFp2 c.cpu).spAligned = true := by
    unfold Arm64.State.spAligned
    rw [returned.sp]
    change (c.cpu.sp - 96#64 &&& 15#64 == 0#64) = true
    simp [c.frameAligned]
  change SerialResult c
  have exit : complete c.cpu = restoreState (afterFp2 c.cpu) 96#64 :=
    complete_restore _ aligned (frame_readable start returned)
  have link : (complete c.cpu).pc = c.cpu.readReg64 .lr := by
    rw [exit]
    exact frame_saved start returned 1
  have stack : (complete c.cpu).sp = c.cpu.sp := by
    rw [exit]
    change (afterFp2 c.cpu).sp + 96#64 = c.cpu.sp
    rw [returned.sp, frameRegion, BitVec.sub_add_cancel]
  refine ⟨link, stack, ?_, ?_, ?_⟩
  · rw [exit, restore_live]
    exact returned.live
  · rw [exit, restore_memory]
  · intro i
    rw [exit, restored_register]
    exact frame_saved start returned i

end Crypto.BlsG2Neg.ARM64
