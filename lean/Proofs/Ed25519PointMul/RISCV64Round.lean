import Proofs.Ed25519PointMul.RISCV64ChildReplay
import Proofs.Ed25519PointMul.RISCV64Suffix

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed fields)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem doubleValid {base : Addr} (c : Call base) : (doubledRegion c.cpu).Valid :=
  slice_valid c.stack.ram.noWrap (by change 1008 ≤ 1248; decide) (by decide)

theorem snapshotValid {base : Addr} (c : Call base) : (snapshotRegion c.cpu).Valid :=
  slice_valid c.stack.ram.noWrap (by change 1136 ≤ 1248; decide) (by decide)

theorem roundOutside {base : Addr} (c : Call base) {off len : Nat} (inside : off + len ≤ 1008)
    (positive : 0 < len) (p : Addr) (away : ¬(roundScratch c.cpu).Contains p) :
    ¬(slice (stackRegion c.cpu) off len).Contains p := by
  have span : slice (stackRegion c.cpu) off len = slice (roundScratch c.cpu) off len := by
    unfold roundScratch slice
    simp
  rw [span]
  intro h
  have valid : (roundScratch c.cpu).Valid :=
    slice_valid c.stack.ram.noWrap (by change 1008 ≤ 1248; decide) (by decide)
  exact away (slice_inside valid inside positive p h)

theorem roundKeepsSnapshot {base : Addr} (c : Call base) {s t : CPU}
    (frame : ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.cells p = s.mem.cells p) :
    pointAt t (snapshotRegion c.cpu).base = pointAt s (snapshotRegion c.cpu).base := by
  apply pointAt_congr (snapshotValid c) rfl
  intro p held
  apply read8_of_cell
  exact frame p (fun hit => c.separated (a := 0) (m := 1008) (b := 1008) (n := 128)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨hit, held⟩)

theorem scalarPreserved {base : Addr} (c : Call base) {s t : CPU} {events past : List (List Access)}
    (prefixRun : Trace base c.cpu c.start past s) (path : Trace base c.cpu s events t) :
    scalarAt t (scalarRegion c.cpu).base = scalarAt s (scalarRegion c.cpu).base := by
  apply Vector.ext
  intro j fits
  simp only [scalarAt, Vector.getElem_ofFn]
  let p := (scalarRegion c.cpu).base + BitVec.ofNat 64 j
  have common : shared base c.cpu p :=
    .inr (.inr (.inl (caller_region_contains_offset (scalarRegion c.cpu) c.scalarRAM.noWrap j fits)))
  have before := c.sharedCells prefixRun p common
  have after := c.sharedCells (prefixRun.append path) p common
  exact congrArg UInt8.ofBitVec (read8_of_cell p (after.trans before.symm))

structure RoundInputs {base : Addr} (c : Call base) (s : CPU) (i : Fin 256) : Prop where
  pc : s.pc = base + 172#64
  stack : s.reg 2#5 = (frameRegion c.cpu).base
  idx : s.reg 18#5 = BitVec.ofNat 64 i.val
  scalar : s.reg 9#5 = (scalarRegion c.cpu).base
  dest : s.reg 8#5 = (outputRegion c.cpu).base

structure RoundResult {base : Addr} (c : Call base) (s t : CPU) (i : Fin 256) : Prop where
  pc : t.pc = if 0 < i.val then base + 172#64 else base + 254#64
  stack : t.reg 2#5 = (frameRegion c.cpu).base
  idx : t.reg 18#5 = BitVec.ofNat 64 i.val - 1#64
  scalar : t.reg 9#5 = (scalarRegion c.cpu).base
  dest : t.reg 8#5 = (outputRegion c.cpu).base
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  frame : ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.cells p = s.mem.cells p

theorem argumentBytes {base : Addr} {c : Call base} {ch : Child} {s u : CPU}
    (d : Dispatch c ch s u) (p : Addr) : pointAt u p = pointAt s p := by unfold pointAt; rw [d.mem]

theorem doubleRight {base : Addr} (c : Call base) {s t : CPU} (result : ChildResult c .double s t) :
    pointAt t (snapshotRegion c.cpu).base = pointAt s (snapshotRegion c.cpu).base := by
  apply roundKeepsSnapshot c
  intro p outside
  exact result.frame p (roundOutside c (off := 192) (len := 560) (by decide) (by decide) p outside)
    (roundOutside c (off := 880) (len := 128) (by decide) (by decide) p outside)

theorem finishRound {base : Addr} (c : Call base) {s u d v a : CPU} {past evA : List (List Access)}
    (i : Fin 256) (input : RoundInputs c s i) (setupD : Dispatch c .double s u)
    (resultD : ChildResult c .double u d) (setupA : Dispatch c .add d v) (resultA : ChildResult c .add v a)
    (pathA : Trace base c.cpu c.start past v) (bodyA : Trace base c.cpu v evA a) :
    Trace base c.cpu a (suffixEvents a) (suffix a) ∧ RoundResult c s (suffix a) i ∧
      pointAt (suffix a) (accumulatorRegion c.cpu).base =
        if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then pointAt a (accumulatorRegion c.cpu).base
          else pointAt d (doubledRegion c.cpu).base := by
  have saved (j : Fin 13) (which : Tracked (frameSlot j.val).register) :
      a.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register :=
    (resultA.saved j).trans ((setupA.saved _ which).trans ((resultD.saved j).trans (setupD.saved _ which)))
  have aScalar : a.reg 9#5 = (scalarRegion c.cpu).base :=
    (saved ⟨2, by decide⟩ (.inr (.inl rfl))).trans input.scalar
  have aIndex : a.reg 18#5 = BitVec.ofNat 64 i.val :=
    (saved ⟨3, by decide⟩ (.inr (.inr (.inl rfl)))).trans input.idx
  have aDest : a.reg 8#5 = (outputRegion c.cpu).base :=
    (saved ⟨1, by decide⟩ (.inl rfl)).trans input.dest
  have aFrame (p : Addr) (outside : ¬(roundScratch c.cpu).Contains p) : a.mem.cells p = s.mem.cells p := by
    have ds := roundOutside c (off := 192) (len := 560) (by decide) (by decide) p outside
    have dr := roundOutside c (off := 880) (len := 128) (by decide) (by decide) p outside
    have ass := roundOutside c (off := 0) (len := 752) (by decide) (by decide) p outside
    have ar := roundOutside c (off := 752) (len := 128) (by decide) (by decide) p outside
    exact (resultA.frame p ass ar).trans ((congrArg (fun m : Arm64.Memory => m.cells p) setupA.mem).trans
      ((resultD.frame p ds dr).trans (congrArg (fun m : Arm64.Memory => m.cells p) setupD.mem)))
  have keptDouble : pointAt a (doubledRegion c.cpu).base = pointAt d (doubledRegion c.cpu).base := by
    apply pointAt_congr (doubleValid c) rfl
    intro p hp
    apply read8_of_cell
    have ds : ¬(addStack c.cpu).Contains p := fun hit => c.separated (a := 0) (m := 752) (b := 880) (n := 128)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨hit, hp⟩
    have dest : ¬(accumulatorRegion c.cpu).Contains p := fun hit => c.separated (a := 752) (m := 128) (b := 880) (n := 128)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨hit, hp⟩
    exact (resultA.frame p ds dest).trans (congrArg (fun m : Arm64.Memory => m.cells p) setupA.mem)
  have scalarBytes : scalarAt a (scalarRegion c.cpu).base = scalarAt s (scalarRegion c.cpu).base := by
    apply Vector.ext
    intro j fits
    simp only [scalarAt, Vector.getElem_ofFn]
    let p := (scalarRegion c.cpu).base + BitVec.ofNat 64 j
    have held := caller_region_contains_offset (scalarRegion c.cpu) c.scalarRAM.noWrap j fits
    apply congrArg UInt8.ofBitVec
    apply read8_of_cell
    exact aFrame p (fun hit => c.stackShared p
      (c.sliceContained (off := 0) (len := 1008) (by decide) (by decide) hit) (.inr (.inr (.inl held))))
  obtain ⟨tail, result⟩ := suffixReplay c (pathA.append bodyA) i resultA.pc resultA.stack aIndex aScalar
  refine ⟨tail, ⟨result.pc, result.stack, result.counter, (result.keeps _ (.inr (.inl rfl))).trans aScalar,
    (result.keeps _ (.inl rfl)).trans aDest, ?_, ?_⟩, ?_⟩
  · intro r which
    have publicR : Unchanged r := .inr (.inr which)
    have tracked := tracked_of_unchanged publicR
    exact (result.keeps r publicR).trans ((resultA.platform r which).trans
      ((setupA.saved r tracked).trans ((resultD.platform r which).trans (setupD.saved r tracked))))
  · intro p away
    exact (result.frame p (roundOutside c (off := 752) (len := 128) (by decide) (by decide) p away)).trans (aFrame p away)
  · rw [result.bytes, scalarBytes, keptDouble]

theorem roundReplay {base : Addr} (c : Call base) {s : CPU} {past : List (List Access)}
    (prefixRun : Trace base c.cpu c.start past s) (i : Fin 256) (input : RoundInputs c s i)
    (valid : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (right : WellFormed (pointAt s (snapshotRegion c.cpu).base)) :
    ∃ t events, Trace base c.cpu s events t ∧ events.length ≤ 5276 ∧ RoundResult c s t i ∧
      ∃ doubled added,
        (fields doubled).point = Crypto.Ed25519.PublicKey.double (fields (pointAt s (accumulatorRegion c.cpu).base)).point ∧
        (fields added).point = Crypto.Ed25519.PublicKey.add (fields doubled).point (fields (pointAt s (snapshotRegion c.cpu).base)).point ∧
        pointAt t (accumulatorRegion c.cpu).base = if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then added else doubled := by
  let u := called .double s
  have setupD := dispatch c .double prefixRun input.pc input.stack
  let pathD := prefixRun.append setupD.path
  have validD : WellFormed (pointAt u (Child.input .double c.cpu).base) :=
    (argumentBytes setupD _).symm ▸ valid
  obtain ⟨d, ed, retD, resultD, countD⟩ := doubleReplay c setupD pathD validD
  let v := called .add d
  have setupA := dispatch c .add (pathD.append retD) resultD.pc resultD.stack
  let pathA := (pathD.append retD).append setupA.path
  have validA : WellFormed (pointAt v (Child.input .add c.cpu).base) :=
    (argumentBytes setupA _).symm ▸ resultD.valid
  have copied := (argumentBytes setupA (snapshotRegion c.cpu).base).trans
    ((doubleRight c resultD).trans (argumentBytes setupD (snapshotRegion c.cpu).base))
  have rightA : WellFormed (pointAt v (snapshotRegion c.cpu).base) := copied.symm ▸ right
  obtain ⟨a, ea, retA, resultA, countA⟩ := addReplay c setupA pathA validA rightA
  obtain ⟨after, step, value⟩ := finishRound c i input setupD resultD setupA resultA pathA retA
  refine ⟨suffix a, _, setupD.path.append (retD.append (setupA.path.append (retA.append after))),
    ?_, step, pointAt d (doubledRegion c.cpu).base, pointAt a (accumulatorRegion c.cpu).base, ?_, ?_, value⟩
  · simp only [List.length_append, observePolyCode_length, suffixEvents_length]
    change 3 + (ed.length + (4 + (ea.length + 139))) ≤ 5276
    change ed.length ≤ 2332 at countD
    change ea.length ≤ 2798 at countA
    omega
  · have eq := resultD.coordinates
    rw [argumentBytes setupD] at eq
    exact eq
  · have eq := resultA.coordinates
    rw [argumentBytes setupA (Child.input .add c.cpu).base, copied] at eq
    exact eq

#print axioms roundReplay

end Crypto.Ed25519.PointMul.RISCV64
