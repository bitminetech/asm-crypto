import Proofs.KzgFrInverse.RISCVResultFrame

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot epilogue_restores enteredFrame_sp restoredFrame_memory)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def powerReturned (s : CPU) := afterFrame 64 (copiedOutput s)
def serial (s : CPU) := afterFrame 0 (powerReturned s)
def powerFinishEvents (s : CPU) := observations (epilogue 64) (copiedOutput s)
def inverseFinishEvents (s : CPU) := observations (epilogue 0) (powerReturned s)

attribute [local irreducible] enteredPower powerFrame bodyOutput copiedOutput readyScan afterFrame
private theorem saved_slot_inside (s : CPU) (offset : Nat) (r : Region) (valid : r.Valid)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset) (size : r.bytes = 104) (i : Fin 104) :
    r.Contains (s.reg 2#5 + BitVec.ofNat 64 (offset + i.val)) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact caller_region_contains_offset r valid i.val (size.symm ▸ i.isLt)

private theorem frame_reads {base : Addr} (c : Invocation base) (s : CPU)
    {events : List (List Access)} (path : LinkedReplay base c.cpu events s)
    (offset : Nat) (r : Region) (valid : r.Valid) (size : r.bytes = 104)
    (baseEq : r.base = s.reg 2#5 + BitVec.ofNat 64 offset)
    (aligned : r.base.toNat % 8 = 0) (inside : ∀ p, r.Contains p → (totalStack c.cpu).Contains p)
    (i : Fin 13) :
    (Access.read (s.reg 2#5 + BitVec.ofNat 64 (offset + 8 * i.val)) .double).permitted s.mem = true := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← baseEq]
  exact path.keeps_access _ (read_access c.cpu.mem r valid aligned
    (fun p h => c.stackRead p (inside p h)) (8 * i.val) (by omega) (by rw [size]; have := i.isLt; omega))

theorem Invocation.power_return_slot {base : Addr} (c : Invocation base) :
    (powerSaved c.cpu).base = (copiedOutput c.cpu).reg 2#5 + 64#64 := by
  rw [power_saved_base, c.output_pointer.2, c.body.stack]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

def beforePowerReturnEvents (s : CPU) := (enterScanEvents s ++ bodyEvents s) ++ outputEvents s

theorem Invocation.before_power_return {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (beforePowerReturnEvents c.cpu) (copiedOutput c.cpu) :=
  (c.initialize.append c.body.trace).append c.copy_out

private theorem Invocation.power_frame_cells {base : Addr} (c : Invocation base) (i : Fin 104) :
    let stage := copiedOutput c.cpu
    let p := stage.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
    stage.mem.cells p =
      (Crypto.HMACSHA256.RISCV64.enteredFrame .entry (enteredPower c.cpu)).mem.cells p := by
  let m := copiedOutput c.cpu
  let start := enteredPower c.cpu
  let p := m.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
  have valid := saved_slot_inside m 64 (powerSaved c.cpu) (power_save_valid c) c.power_return_slot rfl i
  have held := c.power_saved_cell p valid
  have exactFrame : powerFrame c.cpu = Crypto.HMACSHA256.RISCV64.enteredFrame .entry start := by
    unfold powerFrame
    exact (entered_frame_matches start).2
  exact held.trans (congrArg (fun u : CPU => u.mem.cells p) exactFrame)

private theorem Invocation.power_frame_stack {base : Addr} (c : Invocation base) :
    (copiedOutput c.cpu).reg 2#5 =
      (Crypto.HMACSHA256.RISCV64.enteredFrame .entry (enteredPower c.cpu)).reg 2#5 := by
  rw [c.output_pointer.2, c.body.stack, enteredFrame_sp,
    show (enteredPower c.cpu).reg 2#5 = _ from (entered_power_effect c.pc).sp, BitVec.sub_sub]
  rfl

private theorem Invocation.power_frame_link_aligned {base : Addr} (c : Invocation base) :
    ((enteredPower c.cpu).reg 1#5).toNat % 2 = 0 := by
  have link : (enteredPower c.cpu).reg 1#5 = base + 0x28#64 := (entered_power_effect c.pc).link
  have even := c.codeAlignment .inverse
  rw [link, BitVec.toNat_add]
  change (base.toNat + 40) % 2 ^ 64 % 2 = 0
  exact by change base.toNat % 2 = 0 at even; omega

private theorem power_link_from_frame (s t : CPU)
    (sp : t.reg 2#5 = (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).reg 2#5)
    (cells : ∀ i : Fin 104,
      let p := t.reg 2#5 + BitVec.ofNat 64 (64 + i.val)
      t.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .entry s).mem.cells p) :
    t.mem.read64 (t.reg 2#5 + 64#64) = s.reg 1#5 := by
  let m := Crypto.HMACSHA256.RISCV64.enteredFrame .entry s
  have held : t.mem.read64 (t.reg 2#5 + 64#64) = m.mem.read64 (t.reg 2#5 + 64#64) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells ⟨i.val, by have := i.isLt; omega⟩
  have pos : t.reg 2#5 = s.reg 2#5 - 176#64 := sp.trans (enteredFrame_sp .entry s)
  have atLink : m.mem.read64 (s.reg 2#5 - 176#64 + 64#64) = s.reg 1#5 := by
    have word := Crypto.HMACSHA256.RISCV64.enteredFrame_slot .entry s ⟨0, by decide⟩
    simpa only [Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,
      Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize, Fin.val_zero, Nat.mul_zero, Nat.add_zero] using word
  exact held.trans ((congrArg (fun p : Addr => m.mem.read64 (p + 64#64)) pos).trans atLink)

private theorem Invocation.power_link_word {base : Addr} (c : Invocation base) :
    (copiedOutput c.cpu).mem.read64 ((copiedOutput c.cpu).reg 2#5 + 64#64) =
      (enteredPower c.cpu).reg 1#5 :=
  power_link_from_frame (enteredPower c.cpu) (copiedOutput c.cpu) c.power_frame_stack c.power_frame_cells

private theorem Invocation.power_return_pc {base : Addr} (c : Invocation base) :
    (powerReturned c.cpu).pc = base + 0x28#64 := by
  have split : powerReturned c.cpu = Crypto.HMACSHA256.RISCV64.restoredFrame .entry (copiedOutput c.cpu) :=
    (restored_frame_matches _).2
  have layout := Crypto.HMACSHA256.RISCV64.restoredFrame_pc .entry (copiedOutput c.cpu)
  have observed : (powerReturned c.cpu).pc =
      (copiedOutput c.cpu).mem.read64 ((copiedOutput c.cpu).reg 2#5 + 64#64) &&& ~~~(1 : Addr) :=
    (congrArg CPU.pc split).trans layout
  rw [observed, c.power_link_word, Crypto.HMACSHA256.RISCV64.aligned_link _ c.power_frame_link_aligned]
  exact (entered_power_effect c.pc).link

private theorem Invocation.power_return_stack {base : Addr} (c : Invocation base) :
    (powerReturned c.cpu).reg 2#5 = c.cpu.reg 2#5 - 112#64 := by
  have split : powerReturned c.cpu = Crypto.HMACSHA256.RISCV64.restoredFrame .entry (copiedOutput c.cpu) :=
    (restored_frame_matches _).2
  have layout := Crypto.HMACSHA256.RISCV64.restoredFrame_sp .entry (copiedOutput c.cpu)
  have restored : (powerReturned c.cpu).reg 2#5 = (copiedOutput c.cpu).reg 2#5 + 176#64 :=
    (congrArg (fun u : CPU => u.reg 2#5) split).trans layout
  rw [restored, c.power_frame_stack, enteredFrame_sp]
  change (enteredPower c.cpu).reg 2#5 - 176#64 + 176#64 = _
  rw [BitVec.sub_add_cancel]
  exact (entered_power_effect c.pc).sp

private theorem Invocation.power_return_memory {base : Addr} (c : Invocation base) :
    (powerReturned c.cpu).mem = (copiedOutput c.cpu).mem := by
  have split : powerReturned c.cpu = Crypto.HMACSHA256.RISCV64.restoredFrame .entry (copiedOutput c.cpu) :=
    (restored_frame_matches _).2
  exact (congrArg CPU.mem split).trans (restoredFrame_memory .entry _)

private theorem Invocation.power_return_registers {base : Addr} (c : Invocation base) :
    (powerReturned c.cpu).pc = base + 0x28#64 ∧
    (powerReturned c.cpu).reg 2#5 = c.cpu.reg 2#5 - 112#64 ∧
    (powerReturned c.cpu).mem = (copiedOutput c.cpu).mem :=
  ⟨c.power_return_pc, c.power_return_stack, c.power_return_memory⟩

private theorem Invocation.power_return_replay {base : Addr} (c : Invocation base) :
    LinkedReplay base (copiedOutput c.cpu) (powerFinishEvents c.cpu) (powerReturned c.cpu) := by
  let m := copiedOutput c.cpu
  have baseAlign : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [c.power_return_slot]
    exact Crypto.Poly1305.RISCV64.aligned_add _ 64#64
      (by rw [c.output_pointer.2, c.body.stack, ← power_frame_sp c.pc]; exact c.local_stack_aligned) (by decide)
  have body := c.before_power_return
  have readable := frame_reads c m body 64 (powerSaved c.cpu) (power_save_valid c) rfl c.power_return_slot
    baseAlign (power_save_contains c)
  exact FrameSite.power.exit c.output_pointer.1 (body.keeps_code c.code)
    (body.keeps_exec (c.code_grants .power)) readable

theorem Invocation.power_return {base : Addr} (c : Invocation base) :
    LinkedReplay base (copiedOutput c.cpu) (powerFinishEvents c.cpu) (powerReturned c.cpu) ∧
      (powerReturned c.cpu).pc = base + 0x28#64 ∧ (powerReturned c.cpu).reg 2#5 = c.cpu.reg 2#5 - 112#64 ∧
      (powerReturned c.cpu).mem = (copiedOutput c.cpu).mem :=
  ⟨c.power_return_replay, c.power_return_registers⟩

structure SerialResult (c : Invocation base) (out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  result : (readLimbs out.mem (resultArea c.cpu).base).value = encodeValue (EthLib.Cryptography.Bls.Fr.inverse (originalFr c.cpu))
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

def beforeInverseReturnEvents (s : CPU) := beforePowerReturnEvents s ++ powerFinishEvents s

def serialEvents (s : CPU) := beforeInverseReturnEvents s ++ inverseFinishEvents s

theorem Invocation.before_inverse_return {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (beforeInverseReturnEvents c.cpu) (powerReturned c.cpu) :=
  c.before_power_return.append c.power_return_replay

private theorem Invocation.inverse_return_slot {base : Addr} (c : Invocation base) :
    (inverseSaved c.cpu).base = (powerReturned c.cpu).reg 2#5 + 0#64 := by
  rw [inverse_save_base, BitVec.add_zero]
  exact c.power_return_stack.symm

private theorem Invocation.inverse_frame_cells {base : Addr} (c : Invocation base) (i : Fin 104) :
    let m := powerReturned c.cpu
    let p := m.reg 2#5 + BitVec.ofNat 64 (0 + i.val)
    m.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).mem.cells p := by
  let m := powerReturned c.cpu
  let p := m.reg 2#5 + BitVec.ofNat 64 (0 + i.val)
  have valid := saved_slot_inside m 0 (inverseSaved c.cpu) (inverse_save_valid c) c.inverse_return_slot rfl i
  have same := congrArg (fun memory : Arm64.Memory => memory.cells p) c.power_return_memory
  have kept := c.inverse_saved_cell p valid
  have original := congrArg (fun u : CPU => u.mem.cells p) (entered_frame_matches c.cpu).1
  exact same.trans (kept.trans original)

private theorem Invocation.inverse_frame_stack {base : Addr} (c : Invocation base) :
    (powerReturned c.cpu).reg 2#5 = (Crypto.HMACSHA256.RISCV64.enteredFrame .key c.cpu).reg 2#5 :=
  c.power_return_stack.trans (enteredFrame_sp .key c.cpu).symm

private theorem inverse_restore_from_frame (s t : CPU)
    (sp : t.reg 2#5 = (Crypto.HMACSHA256.RISCV64.enteredFrame .key s).reg 2#5)
    (align : (s.reg 1#5).toNat % 2 = 0)
    (cells : ∀ i : Fin 104,
      let p := t.reg 2#5 + BitVec.ofNat 64 (0 + i.val)
      t.mem.cells p = (Crypto.HMACSHA256.RISCV64.enteredFrame .key s).mem.cells p) :
    (afterFrame 0 t).reg 2#5 = s.reg 2#5 ∧ (afterFrame 0 t).pc = s.reg 1#5 ∧
      ∀ i : Fin 13, (afterFrame 0 t).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  rw [(restored_frame_matches t).1]
  exact epilogue_restores .key s t sp align cells

private theorem Invocation.inverse_frame_restore {base : Addr} (c : Invocation base) :
    (serial c.cpu).reg 2#5 = c.cpu.reg 2#5 ∧ (serial c.cpu).pc = c.cpu.reg 1#5 ∧
      ∀ i : Fin 13, (serial c.cpu).reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register :=
  inverse_restore_from_frame c.cpu (powerReturned c.cpu) c.inverse_frame_stack c.returnAligned c.inverse_frame_cells

private theorem Invocation.serial_memory {base : Addr} (c : Invocation base) :
    (serial c.cpu).mem = (copiedOutput c.cpu).mem := by
  have split : serial c.cpu = Crypto.HMACSHA256.RISCV64.restoredFrame .key (powerReturned c.cpu) :=
    (restored_frame_matches _).1
  exact (congrArg CPU.mem split).trans ((restoredFrame_memory .key _).trans c.power_return_memory)

private theorem Invocation.serial_replay {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (serialEvents c.cpu) (serial c.cpu) := by
  let m := powerReturned c.cpu
  have align : (inverseSaved c.cpu).base.toNat % 8 = 0 := by
    rw [inverse_save_base, BitVec.toNat_sub]
    have orig := c.stackAligned
    change (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  have before := c.before_inverse_return
  have grants := frame_reads c m before 0 (inverseSaved c.cpu) (inverse_save_valid c) rfl c.inverse_return_slot align
    (inverse_save_contains c)
  have last := FrameSite.inverse.exit c.power_return_pc (before.keeps_code c.code)
    (before.keeps_exec (c.code_grants .inverse)) grants
  exact before.append last

theorem Invocation.serial_result {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (serialEvents c.cpu) (serial c.cpu) ∧ SerialResult c (serial c.cpu) := by
  have frame := c.inverse_frame_restore
  refine ⟨c.serial_replay, ⟨frame.2.1, frame.1, frame.2.2, ?_, ?_⟩⟩
  · rw [c.serial_memory]
    exact c.copied_value
  · intro p stack result
    rw [c.serial_memory]
    exact (c.power_cell p (fun h => stack (c.operand_contains p h)) result).trans (c.entry_cell p stack)

end Crypto.Kzg.FrInverse.RISCV64
