import Proofs.Ed25519PublicKey.ARM64PointFootprint
import Proofs.Ed25519PublicKey.ARM64MulCounter
import Proofs.Ed25519PublicKey.ARM64SnapshotRead

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (address_delta runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

private theorem doubled_shape (s : Arm64.State) : mulDoubled s = pointReturned .doubling (mulDoubleEntry s) := rfl
private theorem added_shape (s : Arm64.State) : mulAdded s = pointReturned .addition (mulAddEntry s) := rfl

attribute [local irreducible] mulAdded mulDoubled mulMasked mulSelected

private theorem double_arg_memory (s : Arm64.State) : (runDecoded mulDoubleArgs s).mem = s.mem := rfl
private theorem add_arg_memory (s : Arm64.State) : (runDecoded mulAddArgs s).mem = s.mem := rfl

theorem double_entry_memory (s : Arm64.State) : (mulDoubleEntry s).mem = s.mem :=
  ((linkedBranch_effect (mulDoubleSite s) _).memory).trans (double_arg_memory s)

theorem add_entry_memory (s : Arm64.State) : (mulAddEntry s).mem = (mulDoubled s).mem :=
  ((linkedBranch_effect (mulAddSite s) _).memory).trans (add_arg_memory (mulDoubled s))

attribute [local irreducible] mulDoubleEntry mulAddEntry pointOperands pointReturned

private theorem offDouble (s : Arm64.State) :
    (mulDoubleEntry s).readReg64 .x0 = (mulDoubleEntry s).sp + parentResultOffset .doubling := by
  obtain ⟨arg, sp⟩ := mulDoubleEntry_geometry s
  rw [arg, sp, parentResultOffset, BitVec.add_zero]

private theorem offAdd (s : Arm64.State) :
    (mulAddEntry s).readReg64 .x0 = (mulAddEntry s).sp + parentResultOffset .addition := by
  obtain ⟨arg, sp⟩ := mulAddEntry_geometry s
  rw [arg, sp]
  rfl

set_option maxRecDepth 8192 in
private theorem doubled_stack {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s) :
    (mulDoubled s).sp = s.sp := by
  have operands := pointOperands_geometry .doubling (mulDoubleEntry s) data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible)
  rw [doubled_shape]
  exact (pointReturned_stack place.double data.doubleReturn operands.1).trans (mulDoubleEntry_geometry s).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem doubled_above {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (off : Nat) (above : 256 ≤ off) (bounded : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (mulDoubled s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have step := pointReturned_keepsAbove place.double data.doubleFrame data.doubleCopy
    (by intro impossible; cases impossible) (offDouble s) data.doubleReturn off
    (by change 128 ≤ off; omega) bounded
  have position : p = (mulDoubleEntry s).sp + BitVec.ofNat 64 off := by rw [(mulDoubleEntry_geometry s).2]
  have retained : (mulDoubled s).mem.cells p = (mulDoubleEntry s).mem.cells p := by
    rw [doubled_shape, position]
    exact step
  exact retained.trans (congrArg (fun m : Arm64.Memory => m.cells p) (double_entry_memory s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem mulAdded_keepsAbove {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (off : Nat) (above : 256 ≤ off) (bounded : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (mulAdded s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  have step := pointReturned_keepsAbove place.add data.addFrame data.addCopyLeft
    (fun _ => data.addCopyRight) (offAdd s) data.addReturn off (by change 256 ≤ off; exact above) bounded
  have position : p = (mulAddEntry s).sp + BitVec.ofNat 64 off := by
    rw [(mulAddEntry_geometry s).2, doubled_stack place data]
  have retained : (mulAdded s).mem.cells p = (mulAddEntry s).mem.cells p := by
    rw [added_shape, position]
    exact step
  exact retained.trans ((congrArg (fun m : Arm64.Memory => m.cells p) (add_entry_memory s)).trans
    (doubled_above place data off above bounded))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem mulAdded_keepsUnselected {base s} (place : MulRoundPlacement base s)
    (frame : SnapshotFrameGrant (mulAddEntry s))
    (left : SnapshotSequenceGrant (pointTarget .addition (mulAddEntry s)) .x1 0)
    (right : SnapshotSequenceGrant (pointLeft .addition (mulAddEntry s)) .x2 128)
    (ready : PointReturnRead .addition (mulAddEntry s)) :
    pointAt (mulAdded s) (mulAdded s).sp = pointAt (mulDoubled s) (mulAdded s).sp := by
  have operands := pointOperands_geometry .addition (mulAddEntry s) frame left (fun _ => right)
  have stack : (mulAdded s).sp = (mulAddEntry s).sp := by
    rw [added_shape]
    exact pointReturned_stack place.add ready operands.1
  apply pointAt_of_cells
  intro j
  have step := pointReturned_keepsOutside place.add frame left (fun _ => right) (offAdd s)
    ready j.val (.inl (by change j.val < 128; exact j.isLt)) (by have := j.isLt; omega)
  let p := (mulAdded s).sp + BitVec.ofNat 64 j.val
  have retained : (mulAdded s).mem.cells p = (mulAddEntry s).mem.cells p := by
    dsimp only [p]
    rw [stack, added_shape]
    exact step
  exact retained.trans (congrArg (fun m : Arm64.Memory => m.cells p) (add_entry_memory s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem mulRound_keepsAbove {base s} (place : MulRoundPlacement base s) (data : MulRoundResources s)
    (i : Fin 256) (index : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val)
    (off : Nat) (above : 256 ≤ off) (bounded : off ≤ 1024) :
    let p := s.sp + BitVec.ofNat 64 off
    (mulRound s).sp = s.sp ∧ (mulRound s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  obtain ⟨doubleSP, addSP⟩ := mulCallee_stacks place data
  have addedSP := addSP.trans doubleSP
  have mask := mulMask_effect (mulAdded s) place.scalar
  have maskIndex : (mulMasked s).readReg64 .x21 = (mulAdded s).readReg64 .x21 := by
    unfold mulMasked
    exact mask.index
  have maskSP : (mulMasked s).sp = (mulAdded s).sp := by
    unfold mulMasked
    exact mask.stack
  have maskMem : (mulMasked s).mem = (mulAdded s).mem := by
    unfold mulMasked
    exact mask.mem
  have selected := selectPrefix_effect (mulMasked s) (scalarSelected (mulAdded s)) place.select 16 (by decide)
  have chooseIndex : (mulSelected s).readReg64 .x21 = (mulMasked s).readReg64 .x21 := by
    unfold mulSelected
    exact selected.index
  have chooseSP : (mulSelected s).sp = (mulMasked s).sp := by
    unfold mulSelected
    exact selected.stack
  have chooseMem : (mulSelected s).mem = writeWords (mulMasked s).mem (mulMasked s).sp
      (selectedFieldWord (mulMasked s) (scalarSelected (mulAdded s))) 16 := by
    unfold mulSelected
    exact selected.memory
  have latch := mulLatch_effect (mulSelected s) i (chooseIndex.trans (maskIndex.trans index))
  have latchSP : (mulRound s).sp = (mulSelected s).sp := latch.sp
  refine ⟨latchSP.trans (chooseSP.trans (maskSP.trans addedSP)), ?_⟩
  have outside : 128 ≤ (p - (mulMasked s).sp).toNat := by
    rw [maskSP, addedSP, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2^64)]
    omega
  have latchMem : (mulRound s).mem = (mulSelected s).mem := latch.mem
  change (mulRound s).mem.cells p = s.mem.cells p
  rw [latchMem, chooseMem, writeWords_outside _ _ _ 16 _ outside, maskMem]
  exact mulAdded_keepsAbove place data off above bounded

private theorem prefixStep (s : Arm64.State) (n : Nat) :
    mulPrefix s (n + 1) = mulRound (mulPrefix s n) := rfl

attribute [local irreducible] mulPrefix mulRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
theorem mulPrefix_keepsAbove {base s} (place : PointMulPlacement base s)
    (data : ∀ i < 256, MulRoundResources (mulPrefix s i))
    (n : Nat) (bound : n ≤ 256) (off : Nat) (above : 256 ≤ off) (bounded : off ≤ 1024) :
    let p := (mulEntered s).sp + BitVec.ofNat 64 off
    (mulPrefix s n).sp = (mulEntered s).sp ∧ (mulPrefix s n).mem.cells p = (mulEntered s).mem.cells p := by
  induction n with
  | zero => unfold mulPrefix; exact ⟨rfl, rfl⟩
  | succ n ih =>
    have before := ih (by omega)
    have fits : n < 256 := by omega
    have count := mulPrefix_counter place data n fits
    have after := mulRound_keepsAbove (place.round ⟨n, fits⟩) (data n fits)
      ⟨255 - n, by omega⟩ count off above bounded
    rw [prefixStep]
    refine ⟨after.1.trans before.1, ?_⟩
    have cell : (mulRound (mulPrefix s n)).mem.cells ((mulEntered s).sp + BitVec.ofNat 64 off) =
        (mulPrefix s n).mem.cells ((mulEntered s).sp + BitVec.ofNat 64 off) := by
      rw [← before.1]
      exact after.2
    exact cell.trans before.2

end Crypto.Ed25519.PublicKey.ARM64
