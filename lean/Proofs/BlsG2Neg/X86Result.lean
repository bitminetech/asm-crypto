import Proofs.BlsG2Neg.X86Path

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.BlsG2Neg.ARM64 (coefficients_from_cells read_disjoint read_copied copyCoordinateWords)
open Crypto.X86_64 (byteView byteView_read64 savedReg platformState)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_word frame_saved_memory frame_saved_outside)
open Crypto.BlsG1Neg (written_cells_outside)

attribute [local irreducible] afterFp2 complete prepared called
structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  reference : Crypto.BlsG2Neg.Result (pointAt (byteView c.cpu.mem) (source c.cpu))
    (pointAt (byteView out.mem) (destination c.cpu))
  statusCode : out.regs.get .rax = 0#64
  ethlib : EthLibResult (pointAt (byteView c.cpu.mem) (source c.cpu))
    (pointAt (byteView out.mem) (destination c.cpu))
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (X86_64.stack c.cpu)
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem copied_read (m : Arm64.Memory) (src dst : Val) :
    readCoefficients (writeCoordinate m src dst) dst = readCoefficients m src := read_copied _ _ _

private theorem source_read {base : Val} (c : Invocation base) (i : Fin 3) :
    readCoefficients (byteView (pushedMemory c.cpu 6)) (coordinate (source c.cpu) i) =
      readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) i) := by
  rw [← frame_saved_memory .key c.cpu]
  apply coefficients_from_cells (coordinate_valid c.sourceExtent i)
  intro p owns
  apply byte_view_cell
  exact frame_saved_outside .key c.cpu p (caller_outside_delta _ c.savedExtent p (fun inside =>
    c.frameSource p ⟨c.savedInside inside, coordinate_inside c.sourceExtent i owns⟩))

private theorem output_read {base : Val} (c : Invocation base) (r : Ready c) (f : Fp2Returned c)
    (i : Fin 3) (outsideY : i ≠ 1) :
    readCoefficients (byteView (afterFp2 c.cpu).mem) (coordinate (destination c.cpu) i) =
      readCoefficients (byteView (prepared c.cpu).mem) (coordinate (destination c.cpu) i) := by
  apply coefficients_from_cells (coordinate_valid c.destinationExtent i)
  intro address inside
  have inPoint := coordinate_inside c.destinationExtent i inside
  have notFrame := fun h => c.frameDestination address ⟨h, inPoint⟩
  calc
    _ = (byteView (called c.cpu).mem).cells address :=
      byte_view_cell _ _ _ (f.outside address (fun h =>
        coordinate_disjoint c.destinationExtent c.destinationExtent (.inl rfl) outsideY address ⟨inside, h⟩)
        (fun h => notFrame (r.scratchInside h)))
    _ = _ := by
      rw [r.memory]
      exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
        (caller_outside_delta _ c.call_slot address (fun h => notFrame (c.call_slot_inside h)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial_value {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : Fp2Returned c)
    (done : Returned (afterFp2 c.cpu) (complete c.cpu)) :
    Crypto.BlsG2Neg.Result (pointAt (byteView c.cpu.mem) (source c.cpu))
      (pointAt (byteView (complete c.cpu).mem) (destination c.cpu)) := by
  have zero (a : Val) : coordinate a 0 = a := BitVec.add_zero a
  let m := byteView (pushedMemory c.cpu 6)
  let x := writeCoordinate m (source c.cpu) (destination c.cpu)
  have readX :
      readCoefficients (writeCoordinate x (coordinate (source c.cpu) 2) (coordinate (destination c.cpu) 2))
        (coordinate (destination c.cpu) 0) = readCoefficients x (coordinate (destination c.cpu) 0) :=
    read_disjoint (m := x) (a := coordinateRegion (destination c.cpu) 0)
      (b := coordinateRegion (destination c.cpu) 2) (n := 12) _ rfl rfl
      (coordinate_valid c.destinationExtent 0) (coordinate_valid c.destinationExtent 2)
      (coordinate_disjoint c.destinationExtent c.destinationExtent (.inl rfl) (by decide))
  have readZ : readCoefficients x (coordinate (source c.cpu) 2) =
      readCoefficients m (coordinate (source c.cpu) 2) := by
    have fact := read_disjoint (m := m) (a := coordinateRegion (source c.cpu) 2)
      (b := coordinateRegion (destination c.cpu) 0) (n := 12)
      (fun i => m.read64 (source c.cpu + BitVec.ofNat 64 (8 * i))) rfl rfl
      (coordinate_valid c.sourceExtent 2) (coordinate_valid c.destinationExtent 0)
      (coordinate_disjoint c.sourceExtent c.destinationExtent c.sameOrDisjoint (by decide))
    simpa only [x, writeCoordinate, coordinateRegion, zero] using fact
  apply result_of_coordinates
  · change (readCoefficients (byteView (complete c.cpu).mem) (coordinate (destination c.cpu) 0)).bytes =
      (readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) 0)).bytes
    apply congrArg Coefficients.bytes
    rw [done.memory, output_read c r f 0 (by decide), p.memory]
    change readCoefficients (writeCoordinate x (coordinate (source c.cpu) 2) (coordinate (destination c.cpu) 2))
      (coordinate (destination c.cpu) 0) = _
    rw [readX, zero, copied_read]
    simpa only [zero] using source_read c 0
  · unfold pointAt
    rw [done.memory, f.words]
    simpa only [Coefficients.values, Coefficients.bytes, ofLE_words] using f.reference
  · change (readCoefficients (byteView (complete c.cpu).mem) (coordinate (destination c.cpu) 2)).bytes =
      (readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) 2)).bytes
    apply congrArg Coefficients.bytes
    rw [done.memory, output_read c r f 2 (by decide), p.memory, copied_read]
    exact readZ.trans (source_read c 2)

private theorem saved_address {base : Val} {c : Invocation base} {a : Val}
    (within : (⟨savedBase c.cpu, 48⟩ : Region).Contains a) :
    (stack c.cpu).toNat - 48 ≤ a.toNat := by
  rw [saved_base] at within
  have extent := c.frameExtent
  change (frameRegion c.cpu).base.toNat + 128 ≤ 2 ^ 64 at extent
  change ((frameRegion c.cpu).base + 80#64).toNat ≤ a.toNat ∧
    a.toNat < ((frameRegion c.cpu).base + 80#64).toNat + 48 at within
  rw [BitVec.toNat_add, show (80#64).toNat = 80 from rfl,
    Nat.mod_eq_of_lt (by omega : (frameRegion c.cpu).base.toNat + 80 < 2 ^ 64), c.frameAddress] at within
  have enough := c.stackRoom
  omega

private theorem restored_saved {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c)
    (f : Fp2Returned c) (done : Returned (afterFp2 c.cpu) (complete c.cpu)) (i : Fin 6) :
    (complete c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  rw [done.saved, f.stack, BitVec.add_assoc]
  have address : stack c.cpu - 56#64 + (8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    rw [← BitVec.add_assoc]
    change stack c.cpu - 56#64 + 8#64 + _ = stack c.cpu - 48#64 + _
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, savedOffset]
    rw [← BitVec.add_assoc (-56#64), show -56#64 + 8#64 = -48#64 by decide +kernel]
  rw [address]
  have same : (afterFp2 c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.enteredFrame .key c.cpu).mem.readSize .q
        (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64, frame_saved_memory]
    apply read64_eq_of_cells
    intro j
    let loc := savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val
    have stackLoc : (⟨savedBase c.cpu, 48⟩ : Region).Contains loc := by
      dsimp [loc]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.savedExtent _ (by
        have vi := i.isLt
        have vj := j.isLt
        simp only [savedOffset]
        omega)
    have noOutput (k : Fin 3) : ¬(coordinateRegion (destination c.cpu) k).Contains loc :=
      fun h => c.frameDestination loc ⟨c.savedInside stackLoc, coordinate_inside c.destinationExtent k h⟩
    have afterSaved := saved_address stackLoc
    have noChild : ¬(Crypto.BlsFp2NegStandard.X86_64.scratch (called c.cpu)).Contains loc := by
      rw [r.scratchRegion]
      intro h
      change (frameRegion c.cpu).base.toNat ≤ loc.toNat ∧ loc.toNat < (frameRegion c.cpu).base.toNat + 64 at h
      rw [c.frameAddress] at h
      have enough := c.stackRoom
      omega
    have noLink : ¬(⟨stack c.cpu - 64#64, 8⟩ : Region).Contains loc := by
      intro h
      change (stack c.cpu - 64#64).toNat ≤ loc.toNat ∧ loc.toNat < (stack c.cpu - 64#64).toNat + 8 at h
      rw [c.callAddress] at h
      have enough := c.stackRoom
      omega
    have zero : coordinate (destination c.cpu) 0 = destination c.cpu := BitVec.add_zero _
    change (byteView (afterFp2 c.cpu).mem).cells loc = (byteView (pushedMemory c.cpu 6)).cells loc
    rw [byte_view_cell _ _ _ (f.outside loc (noOutput 1) noChild), r.memory,
      Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (caller_outside_delta _ c.call_slot _ noLink),
      p.memory, writeCoordinate, written_cells_outside (n := 12) _ (coordinate_valid c.destinationExtent 2) (noOutput 2),
      writeCoordinate, written_cells_outside (n := 12) _ (by simpa only [coordinateRegion, zero] using coordinate_valid c.destinationExtent 0)
        (by simpa only [coordinateRegion, zero] using noOutput 0)]
  exact same.trans (frame_saved_word .key c.cpu i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem native_result {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : Fp2Returned c)
    (done : Returned (afterFp2 c.cpu) (complete c.cpu))
    (platform : platformState (complete c.cpu) = platformState c.cpu) : Result c (complete c.cpu) := by
  have value := serial_value c p r f done
  refine ⟨value, done.status.trans f.status, result_eq_ethlib c.point value, ?_, done.link.trans (outer_link_unchanged c p r f),
    done.live.trans f.live, restored_saved c p r f done, platform, ?_⟩
  · rw [done.stack, f.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro address _ outside
    rw [done.memory]
    exact Crypto.ARM64.Imported.read8_of_cell address
      (f.preserves_input_cell p r (fun h => outside (.inl h)) (fun h => outside (.inr h)))

theorem transport_result {base : Val} {c : Invocation base} {s : Cpu} {memory : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read memory.read) (serial : Result c s) :
    Result c {s with mem := memory} := by
  have point : pointAt (byteView s.mem) (destination c.cpu) = pointAt (byteView memory) (destination c.cpu) := by
    have words (i : Fin 3) :=
      coefficients_from_cells (m := byteView s.mem) (n := byteView memory) (coordinate_valid c.destinationExtent i)
        (fun p h => byte_view_cell _ _ p (held p (.inr (.inl (coordinate_inside c.destinationExtent i h)))).symm)
    unfold pointAt
    rw [words 0, words 1, words 2]
  refine ⟨?_, serial.statusCode, ?_, serial.stack, serial.returns, serial.live, serial.saved, serial.platform, ?_⟩
  ·
    change Crypto.BlsG2Neg.Result (pointAt (byteView c.cpu.mem) (source c.cpu))
      (pointAt (byteView memory) (destination c.cpu))
    rw [← point]
    exact serial.reference
  · change EthLibResult (pointAt (byteView c.cpu.mem) (source c.cpu)) (pointAt (byteView memory) (destination c.cpu))
    rw [← point]
    exact serial.ethlib
  · exact fun p owns outside => (held p owns).trans (serial.unchanged p owns outside)

end Crypto.BlsG2Neg.X86_64
