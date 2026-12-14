import Proofs.Secp256k1ModPow.ARMExecution
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModMul (NumberBytes)
open Crypto.P256.ModPow (referenceBytes)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

namespace Invocation

variable {base : Word} (c : Invocation base)

def expected : NumberBytes :=
  referenceBytes (toLE 32 (modulusValue c.cpu)) (toLE 32 (originalBase c.cpu)) (toLE 32 (exponentInput c.cpu))

theorem returned_pc : c.returned.pc = c.cpu.readReg64 .lr := by
  rw [c.exit_effect.pc]
  have h := c.saved_value 1
  rw [BitVec.add_assoc] at h
  exact h

theorem returned_stack : c.returned.sp = c.cpu.sp := by
  rw [c.exit_effect.stack, c.loop_stack, BitVec.sub_add_cancel]

theorem restore_register (i : Fin 12) :
    c.returned.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) :=
  (c.exit_effect.saved i).trans (c.saved_value i)

private theorem copy_frame {initial middle out : Arm64.Memory} (r : Crypto.Baseline.Region) (w : Words)
    (p : Word) (size : 32 ≤ r.bytes) (valid : r.Valid) (away : ¬r.Contains p)
    (stored : out = writeLimbs middle r.base w) (before : middle.cells p = initial.cells p) :
    out.cells p = initial.cells p := by
  rw [stored]
  exact (cells_preserved middle r w p size valid away).trans before

private theorem written_memory : c.returned.mem =
    writeLimbs c.loopEnd.mem (c.cpu.readReg64 .x3) (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64)) :=
  c.exit_effect.memory.trans c.resultMemory

theorem returned_frame (p : Word) (awayStack : ¬(stack c.cpu).Contains p)
    (awayOutput : ¬(destination c.cpu).Contains p) : c.returned.mem.cells p = c.cpu.mem.cells p :=
  copy_frame (destination c.cpu) (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64)) p (by decide : 32 ≤ 32)
    c.outputValid awayOutput c.written_memory (c.before_output_frame p awayStack)

private theorem result_cell (i : Fin 4) (j : Fin 8) :
    (scopeAt base c.cpu).protected (c.cpu.readReg64 .x3 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  change (stack c.cpu).Contains _ ∨ (destination c.cpu).Contains _
  right
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.outputValid _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

attribute [local irreducible] Invocation.returned Invocation.loopEnd

private theorem copied_words {out serial middle : Arm64.Memory} (p : Word) (w : Words)
    (stored : serial = writeLimbs middle p w)
    (same : ∀ (i : Fin 4) (j : Fin 8),
      out.cells (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) =
        serial.cells (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val)) :
    readLimbs out p = w := by
  have words (i : Fin 4) : out.read64 (p + BitVec.ofNat 64 (8 * i.val)) = wordAt w i.val := by
    rw [read64_eq_of_cells _ (same i), stored, writeLimbs]
    exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)
  have first := words 0
  change out.read64 (p + 0#64) = w.low at first
  rw [BitVec.add_zero] at first
  have second : out.read64 (p + 8#64) = w.midLow := words 1
  have third : out.read64 (p + 16#64) = w.midHigh := words 2
  have fourth : out.read64 (p + 24#64) = w.high := words 3
  change Words.mk (out.read64 p) (out.read64 (p + 8#64))
    (out.read64 (p + 16#64)) (out.read64 (p + 24#64)) = w
  rw [first, second, third, fourth]

theorem result_words {out : Arm64.State}
    (same : SameCellsOn (scopeAt base c.cpu).protected c.returned.mem out.mem) :
    readLimbs out.mem (c.cpu.readReg64 .x3) = readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64) :=
  copied_words _ _ c.written_memory (fun i j => (same _ (c.result_cell i j)).symm)

theorem result_bytes {out : Arm64.State}
    (same : SameCellsOn (scopeAt base c.cpu).protected c.returned.mem out.mem) :
    toLE 32 (readLimbs out.mem (c.cpu.readReg64 .x3)).value = c.expected := by
  have m := (readLimbs c.cpu.mem (c.cpu.readReg64 .x2)).value_lt
  have x := (baseInput c.cpu).value_lt
  have e := (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value_lt
  change modulusValue c.cpu < 256 ^ 32 at m
  change originalBase c.cpu < 256 ^ 32 at x
  change exponentInput c.cpu < 256 ^ 32 at e
  rw [c.result_words same]
  change toLE 32 (accValue c.loopEnd) = c.expected
  rw [c.loop_value, expected, referenceBytes, ofLE_toLE, ofLE_toLE, ofLE_toLE,
    Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt e]

end Invocation

end Crypto.Secp256k1.ModPow.ARM64
