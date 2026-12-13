import Proofs.BlsFp2Inverse.RISCVReturn
import Proofs.BlsFp2Inverse.ARMSerial

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryRun memory_frame)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus ofLE_words)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open EthLib.Base.ByteOrder (ofLE)

def savedValue (s : CPU) (i : Nat) : Addr :=
  if i = 0 then s.reg 1#5 else if i = 1 then s.reg 9#5 else s.reg 18#5

theorem saved_formula (s : CPU) :
    savedMemory s = writeWords s.mem (savedFrame s).base (savedValue s) 3 := by
  rw [saved_base]
  simp (config := {decide := true}) only [savedMemory, savedValue, writeWords, layout, if_pos, if_neg,
    BitVec.add_assoc, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
  rfl

theorem saved_valid {base : Addr} (c : Invocation base) : (savedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1216 + 24 ≤ 1248; decide)

theorem saved_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (savedFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1216 + 24 ≤ 1248; decide) p

theorem saved_outside {base : Addr} (c : Invocation base) (p : Addr) (away : ¬(savedFrame c.cpu).Contains p) :
    (savedMemory c.cpu).cells p = c.cpu.mem.cells p := by
  rw [saved_formula]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (saved_valid c) p away)

theorem saved_after_body {base : Addr} (c : Invocation base) {s : CPU}
    (body : MemoryRun (layout c.cpu) (nestedFrame c.cpu) (runDecoded enter c.cpu).mem sites s.mem) :
    ReadSame s.mem (savedMemory c.cpu) (savedFrame c.cpu) := by
  intro p holds
  have retained := memory_frame body p ?_ ?_
  · rw [(enter_effect c.cpu).memory] at retained
    exact retained
  · intro site present writes
    have inside := slot_inside (valid_layout c) site.destination (tracked_destination site) p writes
    have temp : (temporaryArea (layout c.cpu)).Disjoint (savedFrame c.cpu) := by
      rw [temporary_slice]
      exact regionSlices_disjoint _ 1120 96 1216 24 (frame_valid c) (by decide)
        (by change 1216 + 24 ≤ 1248; decide)
    cases site
    case squareReal => exact temp p ⟨inside, holds⟩
    case squareImag => exact temp p ⟨inside, holds⟩
    case invertNorm => exact temp p ⟨inside, holds⟩
    case imagMagnitude => exact temp p ⟨inside, holds⟩
    all_goals exact c.outputStack p ⟨inside, saved_inside c p holds⟩
  · intro spill
    exact regionSlices_disjoint _ 0 1120 1216 24 (frame_valid c) (by decide)
      (by change 1216 + 24 ≤ 1248; decide) p ⟨spill, holds⟩

theorem child_saved_word {base : Addr} (c : Invocation base) {s : CPU}
    (same : ReadSame s.mem (savedMemory c.cpu) (savedFrame c.cpu)) (i : Fin 3) :
    s.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = savedValue c.cpu i.val := by
  rw [same.word (saved_valid c) _ (by have := i.isLt; change 8 * i.val + 8 ≤ 24; omega), saved_formula]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

def coefficients (m : Arm64.Memory) (address : Addr) : Crypto.BlsFp2Add.Coefficients :=
  ⟨readLimbs m address, readLimbs m (address + 48#64)⟩

def inputValue (s : CPU) := (coefficients s.mem (layout s).input).bytes
def outputValue (s out : CPU) := (coefficients out.mem (layout s).output).values

theorem initial_values {base : Addr} (c : Invocation base) :
    valueAt (layout c.cpu) (runDecoded enter c.cpu).mem (.input 0) = ofLE (inputValue c.cpu).c0 ∧
      valueAt (layout c.cpu) (runDecoded enter c.cpu).mem (.input 48) = ofLE (inputValue c.cpu).c1 := by
  have input (n : Nat) (known : (Slot.input n).tracked) :
      valueAt (layout c.cpu) (runDecoded enter c.cpu).mem (.input n) =
        (readLimbs c.cpu.mem ((Slot.input n).area (layout c.cpu)).base).value := by
    rw [← slot_value _ known, (enter_effect c.cpu).memory]
    have untouched : ReadSame (savedMemory c.cpu) c.cpu.mem ((Slot.input n).area (layout c.cpu)) := by
      intro p part
      have hit := slot_inside (valid_layout c) (.input n) known p part
      exact saved_outside c p (fun written => c.inputStack p ⟨hit, saved_inside c p written⟩)
    rw [untouched.limbs (slot_valid (valid_layout c) _ known) (by change 48 ≤ 48; decide)]
  constructor
  · rw [input 0 (by decide)]
    change (readLimbs c.cpu.mem ((layout c.cpu).input + 0#64)).value = _
    rw [BitVec.add_zero]
    exact (ofLE_words _).symm
  · rw [input 48 (by decide)]
    exact (ofLE_words _).symm

theorem input_canonical {base : Addr} (c : Invocation base) :
    ofLE (inputValue c.cpu).c0 < modulus ∧ ofLE (inputValue c.cpu).c1 < modulus := by
  unfold inputValue
  simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words]
  exact c.inputReduced

end Crypto.BlsFp2Inverse.RISCV64
