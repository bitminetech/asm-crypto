import Proofs.KzgFrPow.RISCVInvocation
import Proofs.KzgFrInverse.RISCVFramePath
import Proofs.KzgFrInverse.RISCVInitPath

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_sp enteredFrame_pc enteredFrame_reg enteredFrame_outside)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (CodeGrants)

def powerFrame (s : CPU) : CPU := framed 64 s

def entryEvents (s : CPU) : List (List Access) :=
  observations (frame 64) s

theorem power_saved_base (s : CPU) : (powerSaved s).base = s.reg 2#5 - 112#64 := by
  unfold powerSaved totalStack
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem power_save_valid {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : (powerSaved c.cpu).Valid :=
  regionSlice_valid _ 144 104 c.stack_extent (by change 248 ≤ 256; decide)

theorem power_save_contains {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr) (h : (powerSaved c.cpu).Contains p) :
    (totalStack c.cpu).Contains p := regionSlice_inside _ 144 104 c.stack_extent (by change 248 ≤ 256; decide) p h

theorem power_frame_sp (s : CPU) : (powerFrame s).reg 2#5 = s.reg 2#5 - 176#64 := by
  unfold powerFrame
  rw [(entered_frame_matches s).2, enteredFrame_sp]
  rfl

theorem power_frame_register (s : CPU) :
    (powerFrame s).reg 10#5 = s.reg 10#5 ∧ (powerFrame s).reg 11#5 = s.reg 11#5 ∧
      (powerFrame s).reg 12#5 = s.reg 12#5 := by
  have saved (r : Reg) (outside : r ≠ 2#5) : (powerFrame s).reg r = s.reg r := by
    unfold powerFrame
    rw [(entered_frame_matches s).2]
    exact enteredFrame_reg .entry _ r outside
  exact ⟨saved _ (by decide), saved _ (by decide), saved _ (by decide)⟩

theorem power_frame_pc {base : Addr} {s : CPU} (pc : s.pc = powerBase base) :
    (powerFrame s).pc = powerBase base + 0x1c#64 := by
  unfold powerFrame
  rw [(entered_frame_matches s).2, enteredFrame_pc, pc]

private theorem power_frame_address (s : CPU) :
    stackBase 64 s + 64#64 = (powerSaved s).base := by
  rw [power_saved_base]
  change s.reg 2#5 - 176#64 + 64#64 = _
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem Invocation.enter_frames {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    LinkedReplay base c.cpu (entryEvents c.cpu) (powerFrame c.cpu) := by
  have align : (powerSaved c.cpu).base.toNat % 8 = 0 := by
    rw [power_saved_base, BitVec.toNat_sub]
    have h := c.stackAligned
    change (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  have allowed (i : Fin 13) :
      (Access.write (stackBase 64 c.cpu + BitVec.ofNat 64 (64 + 8 * i.val)) .double).permitted c.cpu.mem = true := by
    have fits : 8 * i.val + 8 ≤ (powerSaved c.cpu).bytes := by
      change 8 * i.val + 8 ≤ 104; have := i.isLt; omega
    have good := write_access c.cpu.mem _ (power_save_valid c) align
      (fun p h => c.stackWrite p (power_save_contains c p h)) (8 * i.val) (by omega) fits
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 from rfl, power_frame_address c.cpu]
    exact good
  exact FrameSite.power.enter c.pc c.code (c.code_grants .power) allowed

theorem Invocation.entry_cell {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (outside : ¬(totalStack c.cpu).Contains p) :
    (powerFrame c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noPower : ¬(powerSaved c.cpu).Contains p := fun h => outside (power_save_contains c p h)
  have powerDelta := caller_outside_delta _ (power_save_valid c) p noPower
  unfold powerFrame
  rw [(entered_frame_matches c.cpu).2]
  have limb := enteredFrame_outside .entry c.cpu p
  have savedBase : c.cpu.reg 2#5 - BitVec.ofNat 64 176 + BitVec.ofNat 64 64 = (powerSaved c.cpu).base :=
    power_frame_address c.cpu
  rw [show Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize .entry = 176 from rfl,
    show Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset .entry = 64 from rfl, savedBase] at limb
  exact limb powerDelta

end Crypto.Kzg.FrPow.RISCV64
