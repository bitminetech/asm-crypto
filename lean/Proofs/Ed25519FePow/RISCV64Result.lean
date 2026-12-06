import Proofs.Ed25519FePow.RISCV64Start
import Proofs.Ed25519PublicKey.RISCV64PowerReferenceLayout
import Proofs.Ed25519PublicKey.RISCV64PowerTableBinding

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64 (fieldAt field_result FieldOperation PowerRoundGeometry
  powerSquared powerLoop powerProbeResult powerSetAccumulator snapshotBase snapshotCode
  snapshot_effect_bounded powerSetAccumulator_words powerLoop_control powerLoop_keeps
  powerLoop_stack powerLoop_outside powerField_outside powerSquareEntry squareArgs squareCall
  powerProbe_baseRead powerLoop_baseRead powerLoop_roundGeometry forwardEven)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)

private theorem outside_input {base : Addr} (call : Invocation base) (i : Fin 32) :
    ¬(stackRegion call.cpu).Contains (call.cpu.reg 10#5 + BitVec.ofNat 64 i.val) := by
  intro hit
  have valid : (inputRegion call.cpu).Valid := call.inputRAM.noWrap
  exact call.stackInput _ ⟨hit, caller_region_contains_offset _ valid _ i.isLt⟩

private theorem outside_exponent {base : Addr} (call : Invocation base) (i : Fin 32) :
    ¬(stackRegion call.cpu).Contains (call.cpu.reg 11#5 + BitVec.ofNat 64 i.val) := by
  intro hit
  have valid : (exponentRegion call.cpu).Valid := call.exponentRAM.noWrap
  exact call.stackExponent _ ⟨hit, caller_region_contains_offset _ valid _ i.isLt⟩

theorem input_separation {base : Addr} (call : Invocation base) : InputApart call.cpu := by
  refine ⟨?_, ?_⟩
  · intro i
    have gap := stack_slice_outside call (outside_input call i) 128 104 (by decide) (by decide)
    rw [stack_pointer call.cpu 128 112 (by decide)] at gap
    exact gap
  · intro i j
    let k : Fin 32 := ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    have gap := stack_slice_outside call (outside_input call k) 64 32 (by decide) (by decide)
    rw [stack_pointer call.cpu 64 176 (by decide), BitVec.ofNat_add, ← BitVec.add_assoc] at gap
    simp only [snapshotBase, BitVec.add_zero, snapshot_source, snapshot_stack]
    exact gap

attribute [local irreducible] powerEntered powerSnapshotStart powerLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem entry_preserves_cell (s : CPU) (input : InputApart s) (p : Addr)
    (frame : 104 ≤ (p - savedBase s).toNat) (snapshot : 32 ≤ (p - reservedStack s 64).toNat)
    (accumulator : 32 ≤ (p - (reservedStack s 64 + 32#64)).toNat) :
    (powerEntered s).mem.cells p = s.mem.cells p := by
  let start := powerSnapshotStart s
  let copied := execute (snapshotCode 10#5 0 4) start
  have copy := snapshot_effect_bounded start 10#5 (by decide) 0 4 input.locals
  have midSP : copied.reg 2#5 = reservedStack s 64 := (copy.preserved 2#5 (by decide)).trans (snapshot_stack s)
  have startSP : snapshotBase start 0 = reservedStack s 64 := by
    simp only [snapshotBase, BitVec.add_zero, start, snapshot_stack]
  have first : start.mem.cells p = s.mem.cells p := by
    have memory : start.mem = (powerSaved s).mem := by
      unfold start powerSnapshotStart
      exact arguments_memory (powerSaved s)
    have saved := (caller_enter_execution s 64).2.2
    have before : (powerSaved s).mem = _ := saved
    rw [memory, before]
    exact writeWords_outside _ _ _ _ _ frame
  have second : copied.mem.cells p = start.mem.cells p := by
    rw [show copied.mem = _ from copy.memory, startSP]
    exact writeWords_outside _ _ _ _ _ snapshot
  have last : (execute powerSetAccumulator copied).mem.cells p = copied.mem.cells p := by
    rw [powerSetAccumulator_words, midSP]
    exact writeWords_outside _ _ _ _ _ accumulator
  have shape : (powerEntered s).mem.cells p = (execute powerSetAccumulator copied).mem.cells p :=
    congrArg (fun cpu : CPU => cpu.mem.cells p) (setup_shape s)
  exact shape.trans (last.trans (second.trans first))

structure ExponentSnapshot (s : CPU) (e : Nat) : Prop where
  words : ∀ i : Fin 4, s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val)) = exponentWord e i.val
  accumulator : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
    (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (s.reg 2#5 + 32#64)).toNat
  scratch : ∀ i : Fin 4, ∀ j : Fin 8, 64 ≤
    (s.reg 18#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (s.reg 2#5 - 64#64)).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem exponent_snapshot {base : Addr} (call : Invocation base) :
    ExponentSnapshot (powerEntered call.cpu) (ofLE (fieldAt call.cpu (call.cpu.reg 11#5))) := by
  let s := call.cpu
  have operands := entry_operands s
  have localSP : (stackRegion s).base + 64#64 = reservedStack s 64 := stack_pointer s 64 176 (by decide)
  have acc : (stackRegion s).base + 96#64 = reservedStack s 64 + 32#64 := by
    rw [← localSP, BitVec.add_assoc]
    rfl
  have work : (stackRegion s).base = reservedStack s 64 - 64#64 := by
    rw [← localSP, BitVec.add_sub_cancel]
  have gap (i : Fin 4) (j : Fin 8) (off bytes : Nat) (positive : 0 < bytes) (bound : off + bytes ≤ 240) :
      bytes ≤ (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
        ((stackRegion s).base + BitVec.ofNat 64 off)).toNat := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack_slice_outside call (outside_exponent call ⟨8 * i.val + j.val,
      by have := i.isLt; have := j.isLt; omega⟩) off bytes positive bound
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [operands.2.2, ← exponent_read s (s.reg 11#5) i]
    apply read64_eq_of_cells
    intro j
    have frame := gap i j 128 104 (by decide) (by decide)
    have localInput := gap i j 64 32 (by decide) (by decide)
    have localAcc := gap i j 96 32 (by decide) (by decide)
    rw [stack_pointer s 128 112 (by decide)] at frame
    rw [stack_pointer s 64 176 (by decide)] at localInput
    rw [acc] at localAcc
    exact entry_preserves_cell s (input_separation call) _ frame localInput localAcc
  · intro i j
    rw [operands.2.2, operands.1, ← acc]
    exact gap i j 96 32 (by decide) (by decide)
  · intro i j
    rw [operands.2.2, operands.1, ← work]
    have proof := gap i j 0 64 (by decide) (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using proof

private theorem squared_register (s : CPU) (g : PowerRoundGeometry s) (r : Reg)
    (held : r = 9#5 ∨ r = 18#5) : (powerSquared s).reg r = s.reg r := by
  rcases held with rfl | rfl
  · exact ((field_result .mul _ g.squareEven).registers _ (by decide)).trans
      (execute_keeps_register squareCall _ _ (by decide +kernel))
  · exact ((field_result .mul _ g.squareEven).registers _ (by decide)).trans
      (execute_keeps_register squareCall _ _ (by decide +kernel))

private theorem squared_exponent_word {s : CPU} {e : Nat} (n : Nat) (table : ExponentSnapshot s e)
    (prev : ∀ i < n, PowerRoundGeometry (powerLoop s i))
    (g : PowerRoundGeometry (powerLoop s n)) (idx : Fin 4) :
    let t := powerSquared (powerLoop s n)
    t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * idx.val)) = exponentWord e idx.val := by
  let m := powerLoop s n
  let t := powerSquared m
  have reg : t.reg 18#5 = s.reg 18#5 :=
    (squared_register m g 18#5 (.inr rfl)).trans (powerLoop_keeps s n 18#5 (.inr rfl) prev)
  have sp := powerLoop_stack s n prev
  change t.mem.read64 (t.reg 18#5 + BitVec.ofNat 64 (8 * idx.val)) = _
  rw [reg, ← table.words idx]
  apply read64_eq_of_cells
  intro j
  let p := s.reg 18#5 + BitVec.ofNat 64 (8 * idx.val) + BitVec.ofNat 64 j.val
  have first : t.mem.cells p = m.mem.cells p :=
    powerField_outside m (powerSquareEntry m) true (squareArgs m) g.squareEven p
      (by rw [sp]; exact table.accumulator idx j) (by rw [sp]; exact table.scratch idx j)
  exact first.trans (powerLoop_outside s n p prev (table.accumulator idx j) (table.scratch idx j))

set_option maxRecDepth 8192 in
def round_inputs {base : Addr} (call : Invocation base) :
    RoundInputs (powerEntered call.cpu) (fieldAt call.cpu (call.cpu.reg 10#5))
      (ofLE (fieldAt call.cpu (call.cpu.reg 11#5))) := by
  let s := powerEntered call.cpu
  have control := entry_position call.cpu
  have even : s.pc.toNat % 2 = 0 := by
    rw [show s.pc = _ from control.1, call.entry]
    exact forwardEven base 70 call.even (by decide)
  let geometry := powerLoop_roundGeometry s even control.2
  have table := exponent_snapshot call
  have reference := setup_from_caller call.cpu (input_separation call)
  refine ⟨setup_initial call.cpu, geometry, ?_, ?_, ?_⟩
  · intro n bound
    exact (squared_register (powerLoop s n) (geometry n bound) 9#5 (.inl rfl)).trans
      (powerLoop_control s even control.2 n bound).2
  · intro n bound
    exact squared_exponent_word n table (fun i hi => geometry i (by omega)) (geometry n bound)
      ⟨(254 - n) / 64, by omega⟩
  · intro n bound
    exact (powerProbe_baseRead _ (geometry n bound)).trans
      ((powerLoop_baseRead s n (fun i hi => geometry i (by omega))).trans reference)

end Crypto.Ed25519.FePow.RISCV64
