import Proofs.P256PointLoad.ARMPublicArithmetic

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

private theorem copy_saved_one {base : BitVec 64} {c : Invocation base} {s : State}
    {known : SlotValues} (state : ArithmeticState c s known) (site : s.pc = base + 240#64) :
    ∃ events t, LinkedExecution (imageAt base) s events t ∧ t.pc = base + 264#64 ∧
      ArithmeticState c t (setSlot known .pointZ (montgomery 1)) ∧ events.length = 6 ∧
      events = decodedEvents copyOne s ∧ t = runDecoded copyOne s := by
  let t := runDecoded copyOne s
  have readable (offset : Nat) (fits : offset + 8 ≤ 304) :
      s.mem.canRead (s.readReg64 .x28 + BitVec.ofNat 64 offset) 8 = true :=
    caller_region_read s.mem (poolRegion s) state.engine.work.constants.valid state.engine.work.constants.read offset 8 fits
  have source : ReadBlock s.mem (s.readReg64 .x28 + 40#64) :=
    ⟨readable 40 (by decide), by simpa only [BitVec.add_assoc] using readable 48 (by decide),
      by simpa only [BitVec.add_assoc] using readable 56 (by decide),
      by simpa only [BitVec.add_assoc] using readable 64 (by decide)⟩
  have target : WriteBlock s.mem (s.readReg64 .x19 + 64#64) :=
    write_argument s state.engine.work (.output 64) (by decide)
  have effect := copy_one_effect s source target
  obtain ⟨events, fragment⟩ := fragment_replay copy_one_image site (state.engine.code .parent) (effect.running.trans state.engine.active)
  have replay := replay_linked (imageAt := imageAt base) (routine := Routine.parent) fragment
    (checkStraightLine_permitted copy_one_image)
  have same := state.engine.shared (tableAt base) (by simp [protectedInputs])
  have word : readLimbs s.mem (s.readReg64 .x28 + 40#64) = oneWords := by
    rw [state.engine.table]
    exact (read_limbs_on c.constants.valid same 40 (by change 40 + 32 ≤ 304; decide)).trans c.one
  have reg : EngineRegisters s t := ⟨effect.input, effect.output, effect.pool, effect.stack, effect.running.trans state.engine.active⟩
  have write := effect.memory
  rw [word] at write
  have advanced := engine_after_write (field := .output 64) state.engine
    (destination c state.engine (.output 64) (by decide)) replay reg oneWords write
  have atNext : t.pc = base + 264#64 := by rw [effect.pc, site, BitVec.add_assoc]; rfl
  refine ⟨events, t, replay, atNext, ⟨advanced, ?_⟩, fragment.event_count, fragment.decoded_events, rfl⟩
  intro slot v set
  have stored := slot_after_write state.engine reg .pointZ slot oneWords write
  by_cases hit : slot = .pointZ
  · simp only [setSlot, if_pos hit, Option.some.injEq] at set
    rw [stored, if_pos hit, one_words_value, ← set]
    exact ⟨rfl, montgomery_range 1⟩
  · simp only [setSlot, if_neg hit] at set
    rw [stored, if_neg hit]
    exact state.slots slot v set

private def initialValues (x y : Nat) : SlotValues
  | .localX => some x
  | .localY => some y
  | _ => none

structure Computed {base : BitVec 64} (c : Invocation base) (s : State) : Prop where
  engine : Engine c s
  pc : s.pc = base + 404#64
  x : (slotWords s .pointX).value = montgomery (coordinateValue .x c.cpu)
  y : (slotWords s .pointY).value = montgomery (coordinateValue .y c.cpu)
  z : (slotWords s .pointZ).value = montgomery 1
  square : (slotWords s .temporary).value = squareForCheck (coordinateValue .y c.cpu)
  rhs : (slotWords s .localX).value = rhsForCheck (coordinateValue .x c.cpu)

theorem compute_coordinates {base : BitVec 64} {c : Invocation base} {s : State}
    (entry : Parsed c s) (xBound : coordinateValue .x c.cpu < prime) (yBound : coordinateValue .y c.cpu < prime) :
    ∃ events t, LinkedExecution (imageAt base) s events t ∧ Computed c t ∧ events.length ≤ 2013 := by
  let x := coordinateValue .x c.cpu
  let y := coordinateValue .y c.cpu
  let known := initialValues x y
  have initial : ArithmeticState c s known := by
    refine ⟨entry.engine, ?_⟩
    intro slot v same
    cases slot
    · change some x = some v at same
      cases Option.some.inj same
      exact ⟨by simpa [slotWords, slotArea, slotBuffer, regionSlice, localsRegion, Slot.owner, Slot.offset] using entry.x, xBound⟩
    · change some y = some v at same
      cases Option.some.inj same
      exact ⟨by simpa [slotWords, slotArea, slotBuffer, regionSlice, localsRegion, Slot.owner, Slot.offset] using entry.y, yBound⟩
    all_goals contradiction
  let r2 := Crypto.P256.ModMul.radix ^ 2 % prime
  let xM := fieldValue .mul prime x r2
  let yM := fieldValue .mul prime y r2
  let xSquared := fieldValue .mul prime xM xM
  let xCubed := fieldValue .mul prime xSquared xM
  let twiceX := fieldValue .add prime xM xM
  let threeX := fieldValue .add prime twiceX xM
  let difference := fieldValue .sub prime xCubed threeX
  obtain ⟨after0, l0, pc0, h0, _⟩ := planned_call initial 0 entry.pc (a := x) (b := r2) rfl rfl
  obtain ⟨_, l1, pc1, h1, _⟩ := planned_call h0 1 pc0 (a := y) (b := r2) rfl rfl
  obtain ⟨ez, afterZ, lz, pcz, hz, zCount, _, _⟩ := copy_saved_one h1 pc1
  obtain ⟨after2, l2, pc2, h2, _⟩ := planned_call hz 2 pcz (a := xM) (b := xM) rfl rfl
  obtain ⟨after3, l3, pc3, h3, _⟩ := planned_call h2 3 pc2 (a := xSquared) (b := xM) rfl rfl
  obtain ⟨after4, l4, pc4, h4, _⟩ := planned_call h3 4 pc3 (a := xM) (b := xM) rfl rfl
  obtain ⟨after5, l5, pc5, h5, _⟩ := planned_call h4 5 pc4 (a := twiceX) (b := xM) rfl rfl
  obtain ⟨after6, l6, pc6, h6, _⟩ := planned_call h5 6 pc5 (a := xCubed) (b := threeX) rfl rfl
  obtain ⟨after7, l7, pc7, h7, _⟩ := planned_call h6 7 pc6 (a := difference) (b := montgomery coefficient) rfl rfl
  obtain ⟨_, l8, pc8, h8, _⟩ := planned_call h7 8 pc7 (a := yM) (b := yM) rfl rfl
  have outX := (h8.slots .pointX xM rfl).1
  have outY := (h8.slots .pointY yM rfl).1
  have outZ := (h8.slots .pointZ (montgomery 1) rfl).1
  have square := (h8.slots .temporary (squareForCheck y) rfl).1
  have rhs := (h8.slots .localX (rhsForCheck x) rfl).1
  have path := ((((((((l0.append l1).append lz).append l2).append l3).append l4).append l5).append l6).append l7).append l8
  refine ⟨_, _, path, ⟨h8.engine, pc8, ?_, ?_, outZ, square, rhs⟩, ?_⟩
  · exact outX.trans (montgomery_encode x)
  · exact outY.trans (montgomery_encode y)
  · simp only [List.length_append, zCount]
    have bound0 := field_events_length (nativeCall 0) s
    have bound1 := field_events_length (nativeCall 1) after0
    have bound2 := field_events_length (nativeCall 2) afterZ
    have bound3 := field_events_length (nativeCall 3) after2
    have bound4 := field_events_length (nativeCall 4) after3
    have bound5 := field_events_length (nativeCall 5) after4
    have bound6 := field_events_length (nativeCall 6) after5
    have bound7 := field_events_length (nativeCall 7) after6
    have bound8 := field_events_length (nativeCall 8) after7
    omega

private theorem paired_copy_one {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {known : SlotValues} (left : ArithmeticState a s known) (right : ArithmeticState b t known)
    (pcLeft : s.pc = base + 240#64) (pcRight : t.pc = base + 240#64) :
    ∃ events leftOut rightOut, LinkedExecution (imageAt base) s events leftOut ∧ LinkedExecution (imageAt base) t events rightOut ∧
      leftOut.pc = base + 264#64 ∧ rightOut.pc = base + 264#64 ∧
      ArithmeticState a leftOut (setSlot known .pointZ (montgomery 1)) ∧
      ArithmeticState b rightOut (setSlot known .pointZ (montgomery 1)) := by
  obtain ⟨first, leftOut, leftTrace, leftPC, leftValues, _, leftEvents, leftActual⟩ := copy_saved_one left pcLeft
  obtain ⟨second, rightOut, rightTrace, rightPC, rightValues, _, rightEvents, rightActual⟩ := copy_saved_one right pcRight
  have addresses := same.current_addresses left.engine right.engine (pcLeft.trans pcRight.symm)
  have words := copied_one_events_public addresses (leftActual ▸ leftValues.engine.active) (rightActual ▸ rightValues.engine.active)
  have matched : first = second := leftEvents.trans (words.trans rightEvents.symm)
  exact ⟨first, leftOut, rightOut, leftTrace, matched.symm ▸ rightTrace, leftPC, rightPC, leftValues, rightValues⟩

private theorem parsed_slots {base : BitVec 64} {c : Invocation base} {s : State}
    (entry : Parsed c s) (xBound : coordinateValue .x c.cpu < prime) (yBound : coordinateValue .y c.cpu < prime) :
    ArithmeticState c s (initialValues (coordinateValue .x c.cpu) (coordinateValue .y c.cpu)) := by
  refine ⟨entry.engine, ?_⟩
  intro slot v same
  cases slot
  · change some (coordinateValue .x c.cpu) = some v at same
    cases Option.some.inj same
    exact ⟨by simpa [slotWords, slotArea, slotBuffer, regionSlice, localsRegion, Slot.owner, Slot.offset] using entry.x, xBound⟩
  · change some (coordinateValue .y c.cpu) = some v at same
    cases Option.some.inj same
    exact ⟨by simpa [slotWords, slotArea, slotBuffer, regionSlice, localsRegion, Slot.owner, Slot.offset] using entry.y, yBound⟩
  all_goals contradiction

theorem compute_paired {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) {s t : State}
    (left : Parsed a s) (right : Parsed b t)
    (xBound : coordinateValue .x a.cpu < prime) (yBound : coordinateValue .y a.cpu < prime) :
    ∃ events outLeft outRight, LinkedExecution (imageAt base) s events outLeft ∧
      LinkedExecution (imageAt base) t events outRight ∧ Computed a outLeft ∧ Computed b outRight := by
  let x := coordinateValue .x a.cpu
  let y := coordinateValue .y a.cpu
  let known := initialValues x y
  have leftInit : ArithmeticState a s known := parsed_slots left xBound yBound
  have rightInit : ArithmeticState b t known := by
    have xEq := same.coordinate .x
    have yEq := same.coordinate .y
    have xGood := xEq ▸ xBound
    have yGood := yEq ▸ yBound
    simpa only [known, x, y, xEq, yEq] using parsed_slots right xGood yGood
  let r2 := Crypto.P256.ModMul.radix ^ 2 % prime
  let xM := fieldValue .mul prime x r2
  let yM := fieldValue .mul prime y r2
  let xSquared := fieldValue .mul prime xM xM
  let xCubed := fieldValue .mul prime xSquared xM
  let twiceX := fieldValue .add prime xM xM
  let threeX := fieldValue .add prime twiceX xM
  let difference := fieldValue .sub prime xCubed threeX
  obtain ⟨_, _, l0, r0, pl0, pr0, sl0, sr0⟩ := paired_field_call same leftInit rightInit 0 left.pc right.pc (a := x) (b := r2) rfl rfl
  obtain ⟨_, _, l1, r1, pl1, pr1, sl1, sr1⟩ := paired_field_call same sl0 sr0 1 pl0 pr0 (a := y) (b := r2) rfl rfl
  obtain ⟨_, _, _, lz, rz, plz, prz, slz, srz⟩ := paired_copy_one same sl1 sr1 pl1 pr1
  obtain ⟨_, _, l2, r2path, pl2, pr2, sl2, sr2⟩ := paired_field_call same slz srz 2 plz prz (a := xM) (b := xM) rfl rfl
  obtain ⟨_, _, l3, r3, pl3, pr3, sl3, sr3⟩ := paired_field_call same sl2 sr2 3 pl2 pr2 (a := xSquared) (b := xM) rfl rfl
  obtain ⟨_, _, l4, r4, pl4, pr4, sl4, sr4⟩ := paired_field_call same sl3 sr3 4 pl3 pr3 (a := xM) (b := xM) rfl rfl
  obtain ⟨_, _, l5, r5, pl5, pr5, sl5, sr5⟩ := paired_field_call same sl4 sr4 5 pl4 pr4 (a := twiceX) (b := xM) rfl rfl
  obtain ⟨_, _, l6, r6, pl6, pr6, sl6, sr6⟩ := paired_field_call same sl5 sr5 6 pl5 pr5 (a := xCubed) (b := threeX) rfl rfl
  obtain ⟨_, _, l7, r7, pl7, pr7, sl7, sr7⟩ := paired_field_call same sl6 sr6 7 pl6 pr6 (a := difference) (b := montgomery coefficient) rfl rfl
  obtain ⟨_, _, l8, r8, pl8, pr8, sl8, sr8⟩ := paired_field_call same sl7 sr7 8 pl7 pr7 (a := yM) (b := yM) rfl rfl
  have leftTrace := ((((((((l0.append l1).append lz).append l2).append l3).append l4).append l5).append l6).append l7).append l8
  have rightTrace := ((((((((r0.append r1).append rz).append r2path).append r3).append r4).append r5).append r6).append r7).append r8
  refine ⟨_, _, _, leftTrace, rightTrace, ?_, ?_⟩
  · exact ⟨sl8.engine, pl8, (sl8.slots .pointX xM rfl).1.trans (montgomery_encode x),
      (sl8.slots .pointY yM rfl).1.trans (montgomery_encode y), (sl8.slots .pointZ (montgomery 1) rfl).1,
      (sl8.slots .temporary (squareForCheck y) rfl).1, (sl8.slots .localX (rhsForCheck x) rfl).1⟩
  · have xEq : x = coordinateValue .x b.cpu := same.coordinate .x
    have yEq : y = coordinateValue .y b.cpu := same.coordinate .y
    exact ⟨sr8.engine, pr8, (sr8.slots .pointX xM rfl).1.trans ((montgomery_encode x).trans (congrArg montgomery xEq)),
      (sr8.slots .pointY yM rfl).1.trans ((montgomery_encode y).trans (congrArg montgomery yEq)),
      (sr8.slots .pointZ (montgomery 1) rfl).1,
      (sr8.slots .temporary (squareForCheck y) rfl).1.trans (congrArg squareForCheck yEq),
      (sr8.slots .localX (rhsForCheck x) rfl).1.trans (congrArg rhsForCheck xEq)⟩

end Crypto.P256.PointLoad.ARM64
