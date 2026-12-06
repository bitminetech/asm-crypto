import Proofs.Ed25519PublicKey.RISCV64PowerOutside

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute execute_append callerEnter caller_enter_execution caller_enter_saved reservedStack savedBase)
open Crypto.ARM64.Imported (write64_cells_outside address_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def powerEntrySaved (s : CPU) := execute (callerEnter 64) s
def powerEntryArgs : List Op := [scalar (.add 8 0 12) 2, scalar (.add 18 0 11) 2]
def powerSnapshotStart (s : CPU) := execute powerEntryArgs (powerEntrySaved s)

def powerSetAccumulator : List Op :=
  [scalar (.addi 5 0 1#64) 2, scalar (.store .double 5 2 32#64) 2,
    scalar (.store .double 0 2 40#64) 2, scalar (.store .double 0 2 48#64) 2,
    scalar (.store .double 0 2 56#64) 2, scalar (.addi 9 0 254#64) 4]

theorem accumulator_memory (s : CPU) :
    (execute powerSetAccumulator s).mem =
      (((s.mem.write64 (s.reg 2#5 + 32#64) 1#64).write64 (s.reg 2#5 + 40#64) 0#64).write64
        (s.reg 2#5 + 48#64) 0#64).write64 (s.reg 2#5 + 56#64) 0#64 := by
  simp (config := {decide := true}) [powerSetAccumulator, execute, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write]

theorem snapshot_start_stack (s : CPU) : (powerSnapshotStart s).reg 2#5 = reservedStack s 64 := by
  have saved : (powerEntrySaved s).reg 2#5 = reservedStack s 64 := by
    unfold powerEntrySaved CPU.reg
    rw [(caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 2#5 = _
    simp
  exact (Crypto.Poly1305.RISCV64.execute_keeps_register powerEntryArgs _ _ (by decide +kernel)).trans saved

structure PowerFrameGeometry (s : CPU) : Prop where
  snapshot : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    ((powerSnapshotStart s).reg 10#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
      snapshotBase (powerSnapshotStart s) 0).toNat
  output : PowerOutputAccess (powerComputed s)
  separate : ∀ i : Fin 13, ∀ j : Fin 8, 32 ≤
    (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (powerComputed s).reg 8#5).toNat
  returnEven : (s.reg 1#5).toNat % 2 = 0

private theorem slotFromLocal (s : CPU) (i : Fin 13) (j : Fin 8) :
    savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
      reservedStack s 64 + BitVec.ofNat 64 (64 + 8 * i.val + j.val) := by
  have previous : savedBase s = reservedStack s 64 + 64#64 := by
    unfold savedBase reservedStack
    change s.reg 2#5 - 112#64 = s.reg 2#5 - (112#64 + 64#64) + 64#64
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [previous, BitVec.ofNat_add, BitVec.ofNat_add]
  ac_rfl

private theorem localDelta (base a b : Addr) : base + a - (base + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a = a + base := by ac_rfl
    _ = ((a - b) + b) + base := by rw [BitVec.sub_add_cancel]
    _ = (a - b) + (base + b) := by ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem powerEntry_savedOutside (s : CPU) (g : PowerFrameGeometry s) (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (powerEntered s).mem.cells p = (powerEntrySaved s).mem.cells p := by
  let start := powerSnapshotStart s
  let snapped := execute (snapshotCode 10#5 0 4) start
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have split : powerEntryCode = callerEnter 64 ++ powerEntryArgs ++ snapshotCode 10#5 0 4 ++ powerSetAccumulator := rfl
  have entry : powerEntered s = execute powerSetAccumulator snapped := by
    unfold powerEntered
    rw [split, execute_append, execute_append, execute_append]
    rfl
  have snapshot := snapshot_effect_bounded start 10#5 (by decide) 0 4 g.snapshot
  have base : (snapped.reg 2#5) = reservedStack s 64 :=
    (snapshot.preserved 2#5 (by decide)).trans (snapshot_start_stack s)
  have distance (off : Nat) (bound : off ≤ 56) : 8 ≤ (p - (reservedStack s 64 + BitVec.ofNat 64 off)).toNat := by
    rw [show p = _ from slotFromLocal s i j, localDelta, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  change (powerEntered s).mem.cells p = (powerEntrySaved s).mem.cells p
  rw [entry, accumulator_memory, base]
  rw [write64_cells_outside _ _ _ _ (distance 56 (by decide)),
    write64_cells_outside _ _ _ _ (distance 48 (by decide)),
    write64_cells_outside _ _ _ _ (distance 40 (by decide)),
    write64_cells_outside _ _ _ _ (distance 32 (by decide)),
    show snapped.mem = _ from snapshot.memory]
  have outside : 32 ≤ (p - snapshotBase start 0).toNat := by
    rw [snapshotBase, snapshot_start_stack s, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero,
      show p = _ from slotFromLocal s i j, BitVec.add_comm (reservedStack s 64), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; have := j.isLt; omega)]
    omega
  rw [writeWords_outside _ _ _ _ _ outside]
  rfl

set_option maxRecDepth 8192 in
private theorem powerCopied_outputCells (s : CPU) (g : PowerFrameGeometry s)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (powerCopied s).mem.cells p = (powerComputed s).mem.cells p := by
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  let m := (powerComputed s).mem
  have prefixMemory := (output_prefix (powerComputed s) g.output 4 (by decide)).1
  rw [show (powerCopied s).mem = _ from prefixMemory]
  exact writeWords_outside _ _ _ _ _ (g.separate i j)

private theorem powerComputed_shape (s : CPU) : powerComputed s = powerLoop (powerEntered s) 255 := rfl

attribute [local irreducible] powerComputed powerLoop powerEntered in
set_option maxRecDepth 8192 in
private theorem powerComputed_outside (s : CPU) (p : Addr)
    (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i))
    (result : 32 ≤ (p - ((powerEntered s).reg 2#5 + 32#64)).toNat)
    (scratch : 64 ≤ (p - ((powerEntered s).reg 2#5 - 64#64)).toNat) :
    (powerComputed s).mem.cells p = (powerEntered s).mem.cells p := by
  have shape : (powerComputed s).mem.cells p = (powerLoop (powerEntered s) 255).mem.cells p :=
    congrArg (fun output : CPU => output.mem.cells p) (powerComputed_shape s)
  have outside : (powerLoop (powerEntered s) 255).mem.cells p = (powerEntered s).mem.cells p :=
    powerLoop_outside (powerEntered s) 255 p rounds result scratch
  exact shape.trans outside

attribute [local irreducible] powerCopied powerComputed powerEntered powerEntrySaved in
set_option maxRecDepth 8192 in
private theorem powerCopied_frameCells (s : CPU) (g : PowerFrameGeometry s)
    (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i))
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    (powerCopied s).mem.cells p = (powerEntrySaved s).mem.cells p := by
  let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have output := powerCopied_outputCells s g i j
  have result : 32 ≤ (p - ((powerEntered s).reg 2#5 + 32#64)).toNat := by
    rw [powerEntry_stack s, show p = _ from slotFromLocal s i j, localDelta]
    exact (show ∀ x : Fin 13, ∀ y : Fin 8, 32 ≤
      (BitVec.ofNat 64 (64 + 8 * x.val + y.val) - 32#64).toNat by decide +kernel) i j
  have scratch : 64 ≤ (p - ((powerEntered s).reg 2#5 - 64#64)).toNat := by
    rw [powerEntry_stack s, show p = _ from slotFromLocal s i j,
      show reservedStack s 64 - 64#64 = reservedStack s 64 + (-64#64) from BitVec.sub_eq_add_neg _ _, localDelta]
    exact (show ∀ x : Fin 13, ∀ y : Fin 8, 64 ≤
      (BitVec.ofNat 64 (64 + 8 * x.val + y.val) - (-64#64)).toNat by decide +kernel) i j
  have finish := powerComputed_outside s p rounds result scratch
  have entry : (powerEntered s).mem.cells p = (powerEntrySaved s).mem.cells p :=
    powerEntry_savedOutside s g i j
  change (powerCopied s).mem.cells p = (powerEntrySaved s).mem.cells p
  exact output.trans (finish.trans entry)

private theorem powerEntrySaved_word (s : CPU) (i : Fin 13) :
    (powerEntrySaved s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register :=
  caller_enter_saved s 64 i

attribute [local irreducible] powerCopied powerEntrySaved in
set_option maxHeartbeats 1200000 in
theorem powerSavedCallerReturn (s : CPU) (g : PowerFrameGeometry s)
    (rounds : ∀ i < 255, PowerRoundGeometry (powerLoop (powerEntered s) i)) :
    SavedCallerReturn s (powerCopied s) := by
  refine ⟨g.returnEven, ?_⟩
  intro i
  exact (read64_eq_of_cells _ (powerCopied_frameCells s g rounds i)).trans
    (powerEntrySaved_word s i)

end Crypto.Ed25519.PublicKey.RISCV64
