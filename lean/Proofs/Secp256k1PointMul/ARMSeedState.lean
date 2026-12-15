import Proofs.Secp256k1PointMul.ARMReady

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (kept_limbs read_written_limbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private def seedSlot (s : State) (off : Nat) : Region :=
  regionSlice (traceWorkspace s) (544 + off) 32

private theorem seedSlot_base (s : State) (off : Nat) :
    (seedSlot s off).base = s.sp + BitVec.ofNat 64 off := slot_base s off

private theorem seedSlot_valid {base : BitVec 64} {s : State} (w : Work base s) (off : Nat)
    (fits : off + 32 ≤ 96) : (seedSlot s off).Valid :=
  (read_slot w (544 + off) 32 (by omega)).valid

private theorem seedSlot_disjoint {base : BitVec 64} {s : State} (w : Work base s)
    (off next : Nat) (ordered : off + 32 ≤ next) (fits : next + 32 ≤ 96) :
    (seedSlot s off).Disjoint (seedSlot s next) :=
  regionSlices_disjoint _ _ _ _ _ w.readable.valid (by omega) (by change _ ≤ 832; omega)

private theorem seedSlot_in_point {base : BitVec 64} {s : State} (w : Work base s)
    (off : Nat) (fits : off + 32 ≤ 96) (p : BitVec 64) (inSlot : (seedSlot s off).Contains p) :
    (pointSlot s 0).Contains p := by
  have sub := Crypto.HMACSHA256.regionSlice_subset (traceWorkspace s) (544 + off) 32 544 96
    w.readable.valid (by omega) (by omega) (by change 544 + 96 ≤ 832; decide) p inSlot
  exact sub

theorem Seeded.outside {base : BitVec 64} {s t : State} (w : Work base s) (e : Seeded s t)
    (p : BitVec 64) (away : ¬(pointSlot s 0).Contains p) : t.mem.cells p = s.mem.cells p := by
  have keep (m : Memory) (off : Nat) (value : Crypto.P256.ModAdd.Words) (fits : off + 32 ≤ 96) :
      (writeLimbs m (s.sp + BitVec.ofNat 64 off) value).cells p = m.cells p := by
    have dist := caller_outside_delta _ (seedSlot_valid w off fits) p
      (fun inside => away (seedSlot_in_point w off fits p inside))
    rw [seedSlot_base] at dist
    exact writeWords_outside _ _ _ 4 p dist
  rw [e.memory]
  have out0 := keep s.mem 0 zeroWords (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at out0
  exact (keep _ 64 _ (by decide)).trans ((keep _ 32 _ (by decide)).trans out0)

theorem Seeded.accumulator {base : BitVec 64} {s t : State} (w : Work base s) (e : Seeded s t)
    (one : (readLimbs s.mem (s.readReg64 .x28 + 40#64)).value = infinity.y.raw.val) :
    accumulator t = residues infinity := by
  let oneWords := readLimbs s.mem (s.readReg64 .x28 + 40#64)
  let m0 := writeLimbs s.mem s.sp zeroWords
  let m1 := writeLimbs m0 (s.sp + 32#64) oneWords
  have keep {off next : Nat} (m : Memory) (value : Crypto.P256.ModAdd.Words)
      (ordered : next + 32 ≤ off) (fits : off + 32 ≤ 96) :
      readLimbs (writeLimbs m (s.sp + BitVec.ofNat 64 off) value) (s.sp + BitVec.ofNat 64 next) =
        readLimbs m (s.sp + BitVec.ofNat 64 next) := by
    have apart : (seedSlot s off).Disjoint (seedSlot s next) :=
      fun p h => seedSlot_disjoint w next off ordered fits p ⟨h.2, h.1⟩
    have eq := kept_limbs m (seedSlot s off) (seedSlot s next) value rfl
      (seedSlot_valid w off fits) (seedSlot_valid w next (by omega)) apart 0 (by decide : 0 + 32 ≤ 32)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, seedSlot_base] at eq
    exact eq
  have keep0 := keep m0 oneWords (off := 32) (next := 0) (by decide) (by decide)
  have keep1 := keep m1 zeroWords (off := 64) (next := 0) (by decide) (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at keep0 keep1
  have keep2 := keep m1 zeroWords (off := 64) (next := 32) (by decide) (by decide)
  unfold Crypto.Secp256k1.PointMul.ARM64.accumulator PointAdd.ARM64.readPoint
  rw [e.stack, e.memory]
  change (⟨(readLimbs (writeLimbs m1 (s.sp + 64#64) zeroWords) s.sp).value,
    (readLimbs (writeLimbs m1 (s.sp + 64#64) zeroWords) (s.sp + 32#64)).value,
    (readLimbs (writeLimbs m1 (s.sp + 64#64) zeroWords) (s.sp + 64#64)).value⟩ : PointAdd.Point Nat) = _
  rw [keep1, show readLimbs m1 s.sp = readLimbs m0 s.sp from keep0,
    show readLimbs m0 s.sp = zeroWords from read_written_limbs _ _ _,
    keep2, show readLimbs m1 (s.sp + 32#64) = oneWords from read_written_limbs _ _ _,
    read_written_limbs, show oneWords.value = infinity.y.raw.val from one]
  rfl

theorem Work.seed {base : BitVec 64} {s : State} (w : Work base s) (pc : s.pc = base + 116#64)
    (pool : s.readReg64 .x28 = (constants base).base) :
    LinkedExecution (imageAt base) s (decodedEvents seed s) (runDecoded seed s) ∧
      Seeded s (runDecoded seed s) := by
  have grants (off : Nat) (fits : off + 32 ≤ 96) :
      Crypto.P256.ModAdd.ARM64.WriteBlock s.mem (s.sp + BitVec.ofNat 64 off) := by
    have block := PointDouble.ARM64.write_block _ _ w.writable (544 + off) (by change _ ≤ 832; omega)
    change Crypto.P256.ModAdd.ARM64.WriteBlock s.mem (seedSlot s off).base at block
    simpa only [seedSlot_base] using block
  have readOne : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.readReg64 .x28 + 40#64) := by
    rw [pool]
    exact PointDouble.ARM64.read_block _ _ w.table 40 (by decide : 40 + 32 ≤ 304)
  have apart : (seedSlot s 0).Disjoint (constants base) := by
    exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change 544 + 32 ≤ 832; decide))
      (fun _ h => h)
  have same := kept_limbs s.mem (seedSlot s 0) (constants base) zeroWords rfl
    (seedSlot_valid w 0 (by decide)) w.table.valid apart 40 (by decide : 40 + 32 ≤ 304)
  have keep : readLimbs (writeLimbs s.mem s.sp zeroWords) (s.readReg64 .x28 + 40#64) =
      readLimbs s.mem (s.readReg64 .x28 + 40#64) := by
    simpa only [seedSlot_base, pool, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
  have e := seed_effect s w.aligned (by simpa using grants 0 (by decide)) (grants 32 (by decide))
    (grants 64 (by decide)) readOne keep
  exact ⟨fragment seed_checked pc (w.loaded .main) (e.live.trans w.active), e⟩

end Crypto.Secp256k1.PointMul.ARM64
