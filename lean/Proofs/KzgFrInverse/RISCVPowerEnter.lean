import Proofs.KzgFrInverse.RISCVInverseEnter
import Proofs.KzgFrInverse.RISCVInitPath

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_sp enteredFrame_pc enteredFrame_reg enteredFrame_outside)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def powerFrame (s : CPU) : CPU := framed 64 (enteredPower s)

def entryEvents (s : CPU) : List (List Access) :=
  inverseEnterEvents s ++ observations (frame 64) (enteredPower s)

theorem power_saved_base (s : CPU) : (powerSaved s).base = s.reg 2#5 - 224#64 := by
  unfold powerSaved totalStack
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem power_save_valid {base : Addr} (c : Invocation base) : (powerSaved c.cpu).Valid :=
  regionSlice_valid _ 144 104 c.stack_extent (by change 248 ≤ 368; decide)

theorem power_save_contains {base : Addr} (c : Invocation base) (p : Addr) (h : (powerSaved c.cpu).Contains p) :
    (totalStack c.cpu).Contains p := regionSlice_inside _ 144 104 c.stack_extent (by change 248 ≤ 368; decide) p h

theorem power_frame_sp {base : Addr} {s : CPU} (pc : s.pc = base) :
    (powerFrame s).reg 2#5 = s.reg 2#5 - 288#64 := by
  unfold powerFrame
  rw [(entered_frame_matches (enteredPower s)).2, enteredFrame_sp, show (enteredPower s).reg 2#5 = _ from
    (entered_power_effect pc).sp, BitVec.sub_sub]
  rfl

theorem power_frame_register {base : Addr} {s : CPU} (pc : s.pc = base) :
    (powerFrame s).reg 10#5 = s.reg 10#5 ∧ (powerFrame s).reg 11#5 = s.reg 11#5 ∧
      (powerFrame s).reg 12#5 = (linkedExponent base).base := by
  have effect := entered_power_effect pc
  have saved (r : Reg) (outside : r ≠ 2#5) : (powerFrame s).reg r = (enteredPower s).reg r := by
    unfold powerFrame
    rw [(entered_frame_matches (enteredPower s)).2]
    exact enteredFrame_reg .entry _ r outside
  exact ⟨(saved _ (by decide)).trans effect.destination, (saved _ (by decide)).trans effect.source,
    (saved _ (by decide)).trans effect.exponent⟩

theorem power_frame_pc {base : Addr} {s : CPU} (pc : s.pc = base) :
    (powerFrame s).pc = powerBase base + 0x1c#64 := by
  unfold powerFrame
  rw [(entered_frame_matches (enteredPower s)).2, enteredFrame_pc, show (enteredPower s).pc = _ from
    (entered_power_effect pc).pc]

private theorem power_frame_address {base : Addr} {s : CPU} (pc : s.pc = base) :
    stackBase 64 (enteredPower s) + 64#64 = (powerSaved s).base := by
  rw [power_saved_base]
  change (enteredPower s).reg 2#5 - 176#64 + 64#64 = _
  rw [(entered_power_effect pc).sp, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.enter_frames {base : Addr} (c : Invocation base) :
    LinkedReplay base c.cpu (entryEvents c.cpu) (powerFrame c.cpu) := by
  have first := c.enter_power
  have align : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [power_saved_base, BitVec.toNat_sub]
    have h := c.stackAligned
    change (2 ^ 64 - 224 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  have allowed (i : Fin 13) :
      (Access.write (stackBase 64 (enteredPower c.cpu) + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted (enteredPower c.cpu).mem = true := by
    have fits : 8 * i.val + 8 ≤ (powerSaved c.cpu).bytes := by
      change 8 * i.val + 8 ≤ 104; have := i.isLt; omega
    have good := write_access c.cpu.mem _ (power_save_valid c) align
      (fun p h => c.stackWrite p (power_save_contains c p h)) (8 * i.val) (by omega) fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 from rfl, power_frame_address c.pc]
    exact first.keeps_access _ good
  have atPower := (entered_power_effect c.pc).pc
  have next := FrameSite.power.enter atPower (first.keeps_code c.code) (first.keeps_exec (c.code_grants .power)) allowed
  exact first.append next

theorem Invocation.entry_cell {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(totalStack c.cpu).Contains p) :
    (powerFrame c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noInverse : ¬(inverseSaved c.cpu).Contains p := fun h => outside (inverse_save_contains c p h)
  have noPower : ¬(powerSaved c.cpu).Contains p := fun h => outside (power_save_contains c p h)
  have inverseDelta := caller_outside_delta _ (inverse_save_valid c) p noInverse
  have powerDelta := caller_outside_delta _ (power_save_valid c) p noPower
  have before : (prepared c.cpu).mem.cells p = c.cpu.mem.cells p := by
    unfold prepared
    rw [(entered_frame_matches c.cpu).1]
    apply enteredFrame_outside .key
    rw [inverse_save_base] at inverseDelta
    simpa only [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize, Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inverseDelta
  unfold powerFrame
  rw [(entered_frame_matches (enteredPower c.cpu)).2]
  have limb := enteredFrame_outside .entry (enteredPower c.cpu) p
  have savedBase : (enteredPower c.cpu).reg 2#5 - BitVec.ofNat 64 176 + BitVec.ofNat 64 64 = (powerSaved c.cpu).base :=
    power_frame_address c.pc
  rw [show Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize .entry = 176 from rfl,
    show Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset .entry = 64 from rfl, savedBase] at limb
  rw [limb powerDelta, (entered_power_effect c.pc).memory]
  exact before

end Crypto.Kzg.FrInverse.RISCV64
