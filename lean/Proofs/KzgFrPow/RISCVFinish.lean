import Proofs.KzgFrPow.RISCVResultFrame

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot epilogue_restores enteredFrame_sp restoredFrame_memory)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def serial (s : CPU) := afterFrame 64 (copiedOutput s)
def finishEvents (s : CPU) := observations (epilogue 64) (copiedOutput s)

attribute [local irreducible] powerFrame bodyOutput copiedOutput readyScan afterFrame

private theorem saved_slot_inside (s : CPU) (offset : Nat) (r : Region) (valid : r.Valid)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset) (size : r.bytes = 104) (i : Fin 104) :
    r.Contains (s.reg 2#5 + BitVec.ofNat 64 (offset + i.val)) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact caller_region_contains_offset r valid i.val (size.symm ▸ i.isLt)

private theorem frame_reads {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (s : CPU)
    {events : List (List Access)} (path : LinkedReplay base c.cpu events s)
    (offset : Nat) (r : Region) (valid : r.Valid) (size : r.bytes = 104)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset)
    (aligned : r.base.toNat % 8 = 0) (inside : ∀ p, r.Contains p → (totalStack c.cpu).Contains p)
    (i : Fin 13) :
    (Access.read (s.reg 2#5 + BitVec.ofNat 64 (offset + 8 * i.val)) .double).permitted s.mem = true := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact path.keeps_access _ (read_access c.cpu.mem r valid aligned
    (fun p h => c.stackRead p (inside p h)) (8 * i.val) (by omega) (by rw [size]; have := i.isLt; omega))

theorem Invocation.power_return_slot {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (powerSaved c.cpu).base = (copiedOutput c.cpu).reg 2#5 + 64#64 := by
  rw [power_saved_base, c.output_pointer.2, c.body.stack]
  change c.cpu.reg 2#5 - 112#64 = c.cpu.reg 2#5 - 256#64 + 80#64 + 64#64
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

def beforePowerReturnEvents (s : CPU) := (enterScanEvents s ++ bodyEvents s) ++ outputEvents s

theorem Invocation.before_power_return {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.cpu (beforePowerReturnEvents c.cpu) (copiedOutput c.cpu) :=
  (c.initialize.append c.body.trace).append c.copy_out

private theorem Invocation.power_frame_cells {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (i : Fin 104) :
    let stage := copiedOutput c.cpu
    let p := stage.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
    stage.mem.cells p =
      (Crypto.HMACSHA256.RISCV64.enteredFrame .entry c.cpu).mem.cells p := by
  let m := copiedOutput c.cpu
  let start := c.cpu
  let p := m.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
  have valid := saved_slot_inside m 64 (powerSaved c.cpu) (power_save_valid c) c.power_return_slot rfl i
  have held := c.power_saved_cell p valid
  have exactFrame : powerFrame c.cpu = Crypto.HMACSHA256.RISCV64.enteredFrame .entry start := by
    unfold powerFrame
    exact (entered_frame_matches start).2
  exact held.trans (congrArg (fun u : CPU => u.mem.cells p) exactFrame)

private theorem Invocation.power_frame_stack {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (copiedOutput c.cpu).reg 2#5 =
      (Crypto.HMACSHA256.RISCV64.enteredFrame .entry c.cpu).reg 2#5 := by
  rw [c.output_pointer.2, c.body.stack, accumulator_range c, power_frame_sp c.cpu, enteredFrame_sp]
  rfl

private theorem restore_from_frame (s t : CPU)
    (sp : t.reg 2#5 = (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).reg 2#5)
    (align : (s.reg 1#5).toNat % 2 = 0)
    (cells : ∀ i : Fin 104,
      let p := t.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
      t.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).mem.cells p) :
    (afterFrame 64 t).reg 2#5 = s.reg 2#5 ∧ (afterFrame 64 t).pc = s.reg 1#5 ∧
      ∀ i : Fin 13, (afterFrame 64 t).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  rw [(restored_frame_matches t).2]
  exact epilogue_restores .entry s t sp align cells

private theorem Invocation.serial_memory {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (serial c.cpu).mem = (copiedOutput c.cpu).mem := by
  have split : serial c.cpu = Crypto.HMACSHA256.RISCV64.restoredFrame .entry (copiedOutput c.cpu) :=
    (restored_frame_matches _).2
  exact (congrArg CPU.mem split).trans (restoredFrame_memory .entry _)

private theorem Invocation.power_return_replay {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base (copiedOutput c.cpu) (finishEvents c.cpu) (serial c.cpu) := by
  let m := copiedOutput c.cpu
  have baseAlign : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [c.power_return_slot]
    exact Crypto.Poly1305.RISCV64.aligned_add _ 64#64
      (by rw [c.output_pointer.2, c.body.stack, accumulator_range c]; exact c.local_stack_aligned) (by decide)
  have body := c.before_power_return
  have readable := frame_reads c m body 64 (powerSaved c.cpu) (power_save_valid c) rfl c.power_return_slot
    baseAlign (power_save_contains c)
  exact FrameSite.power.exit c.output_pointer.1 (body.keeps_code c.code)
    (body.keeps_exec (c.code_grants .power)) readable

structure SerialResult {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  result : (readLimbs out.mem (resultArea c.cpu).base).value = answer c.cpu
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def serialEvents (s : CPU) := beforePowerReturnEvents s ++ finishEvents s

theorem Invocation.serial_result {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.cpu (serialEvents c.cpu) (serial c.cpu) ∧ SerialResult c (serial c.cpu) := by
  have frame := restore_from_frame c.cpu (copiedOutput c.cpu) c.power_frame_stack c.returnAligned c.power_frame_cells
  refine ⟨c.before_power_return.append c.power_return_replay, ⟨frame.2.1, frame.1, frame.2.2, ?_, ?_⟩⟩
  · rw [c.serial_memory]
    exact c.copied_value
  · intro p stack result
    rw [c.serial_memory]
    exact (c.power_cell p (fun h => stack (c.operand_contains p h)) result).trans (c.entry_cell p stack)

end Crypto.Kzg.FrPow.RISCV64
