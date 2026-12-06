import Proofs.Ed25519PublicKey.RISCV64PowerReferenceLayout

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register reservedStack savedBase caller_enter_execution)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Invert (exponentWord)

private theorem snapshotStart_exponent (s : CPU) : (powerSnapshotStart s).reg 18#5 = s.reg 12#5 := by
  have saved : (powerEntrySaved s).reg 12#5 = s.reg 12#5 := by
    unfold powerEntrySaved CPU.reg
    rw [(caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 12#5 = _
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have tail (u : CPU) : (execute powerEntryArgs u).reg 18#5 = u.reg 12#5 := by
    simp (config := {decide := true}) [powerEntryArgs, execute, Op.step, Crypto.SHA512Block.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.reg, CPU.put, CPU.advance]
  exact (tail _).trans saved

theorem powerEntered_exponent (s : CPU) : (powerEntered s).reg 18#5 = s.reg 12#5 := by
  rw [powerEntryShape]
  exact (execute_keeps_register powerSetAccumulator _ 18#5 (by decide +kernel)).trans
    ((execute_keeps_register (snapshotCode 11#5 0 4) _ 18#5 (by decide +kernel)).trans
      (snapshotStart_exponent s))

private theorem powerEntryArgs_memory (s : CPU) : (execute powerEntryArgs s).mem = s.mem := rfl

attribute [local irreducible] powerEntrySaved in
private theorem powerSnapshotStart_memory (s : CPU) : (powerSnapshotStart s).mem = (powerEntrySaved s).mem :=
  powerEntryArgs_memory (powerEntrySaved s)

private theorem accumulatorKeeps (s : CPU) (p : Addr)
    (apart : 32 ≤ (p - (s.reg 2#5 + 32#64)).toNat) :
    (execute powerSetAccumulator s).mem.cells p = s.mem.cells p := by
  rw [powerSetAccumulator_words]
  exact writeWords_outside _ _ _ _ _ apart

attribute [local irreducible] powerEntered powerSnapshotStart in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem powerEntered_preserves_cell (s : CPU) (geom : PowerInputCopyGeometry s)
    (p : Addr) (slots : 104 ≤ (p - savedBase s).toNat) (snapshot : 32 ≤ (p - reservedStack s 64).toNat)
    (accumulator : 32 ≤ (p - (reservedStack s 64 + 32#64)).toNat) :
    (powerEntered s).mem.cells p = s.mem.cells p := by
  let start := powerSnapshotStart s
  let copied := execute (snapshotCode 11#5 0 4) start
  have snap := snapshot_effect_bounded start 11#5 (by decide) 0 4 geom.snapshot
  have midStack : copied.reg 2#5 = reservedStack s 64 :=
    (snap.preserved 2#5 (by decide)).trans (snapshot_start_stack s)
  have startSP : snapshotBase start 0 = reservedStack s 64 := by
    unfold snapshotBase
    rw [snapshot_start_stack]
    simp
  have copy : copied.mem.cells p = start.mem.cells p := by
    rw [show copied.mem = _ from snap.memory, startSP]
    exact writeWords_outside _ _ _ _ _ snapshot
  have startCell : start.mem.cells p = s.mem.cells p := by
    rw [show start.mem = _ from powerSnapshotStart_memory s, powerEntrySaved, (caller_enter_execution s 64).2.2]
    exact writeWords_outside _ _ _ _ _ slots
  have next : (execute powerSetAccumulator copied).mem.cells p = copied.mem.cells p :=
    accumulatorKeeps copied p (by rw [midStack]; exact accumulator)
  have shape : (powerEntered s).mem.cells p = (execute powerSetAccumulator copied).mem.cells p :=
    congrArg (fun q : CPU => q.mem.cells p) (powerEntryShape s)
  exact shape.trans (next.trans (copy.trans startCell))

structure PowerTableBinding (s : CPU) : Prop where
  words : ∀ i : Fin 4, s.mem.read64 (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val
  slots : ∀ i : Fin 4, ∀ j : Fin 8, 104 ≤
    (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - savedBase s).toNat
  base : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - reservedStack s 64).toNat
  accumulator : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (reservedStack s 64 + 32#64)).toNat
  multiplierScratch : ∀ i : Fin 4, ∀ j : Fin 8, 64 ≤
    (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (reservedStack s 64 - 64#64)).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerEntered_table (s : CPU) (geom : PowerInputCopyGeometry s) (table : PowerTableBinding s) :
    PowerExponentTable (powerEntered s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [powerEntered_exponent, ← table.words i]
    apply read64_eq_of_cells
    intro j
    exact powerEntered_preserves_cell s geom _ (table.slots i j) (table.base i j) (table.accumulator i j)
  · intro i j
    rw [powerEntered_exponent, powerEntry_stack]
    exact table.accumulator i j
  · intro i j
    rw [powerEntered_exponent, powerEntry_stack]
    exact table.multiplierScratch i j

def powerReference_fromInput (s : CPU) (pcEven : s.pc.toNat % 2 = 0)
    (input : PowerInputCopyGeometry s) (table : PowerTableBinding s) :
    PowerReferenceInput (powerEntered s) (fieldAt s (s.reg 11#5)) :=
  powerReference_fromLinkedTable s pcEven input (powerEntered_table s input table)

end Crypto.Ed25519.PublicKey.RISCV64
