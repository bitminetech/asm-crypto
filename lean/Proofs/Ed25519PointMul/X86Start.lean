import Proofs.Ed25519PointMul.X86Round
import Proofs.Ed25519PointMul.X86EntryFrame

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_reconstruct caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointDouble (fromBytes)
open Crypto.Ed25519.PublicKey (neutralWordValue)
open Crypto.Ed25519.PublicKey.X86_64 (SnapshotSourceDisjoint snapshotWords_effect snapshotSourceWord snapshotWords_keepsRegister)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_byte)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.X86_64 (Event byteView byteView_read64)

set_option maxRecDepth 8192

def neutralBytes : PointBytes := Vector.ofFn fun i => if i.val = 32 ∨ i.val = 64 then 1 else 0

private theorem neutralCoordinates : fromBytes neutralBytes = ⟨0, 1, 1, 0⟩ := by
  have coords : (Crypto.Ed25519.PointEncode.fields neutralBytes).point = ⟨0, 1, 1, 0⟩ := by decide +kernel
  rw [PointDouble.fromBytes_fields, coords]
  simp [PointDouble.fromNat]

theorem neutralValid : WellFormed neutralBytes := by
  rw [PointDouble.formed_iff, neutralCoordinates]
  simp [PointDouble.Extended.WellFormed, PointDouble.Extended.affine, PointDouble.OnCurve]

theorem neutralAffine : (fromBytes neutralBytes).affine = (0, 1) := by
  rw [neutralCoordinates]
  simp [PointDouble.Extended.affine]

def entryEvents (s : Cpu) : List Event :=
  blockObservation mulSave s ++
    (blockObservation mulPointers (mulSaved s) ++
      (blockObservation mulBaseSnapshot (mulPointerReady s) ++
        (blockObservation neutralCode (mulBaseSaved s) ++ blockObservation mulIndexCode (mulNeutral s))))

private theorem startTrace {base : Val} (c : Call base) :
    NativePath base c.borrowed c.cpu (entryEvents c.cpu) (mulEntered c.cpu) ∧
    NativePath base c.borrowed c.cpu
      (blockObservation mulSave c.cpu ++ blockObservation mulPointers (mulSaved c.cpu)) (mulPointerReady c.cpu) ∧
    (entryEvents c.cpu).length = 58 := by
  have proof := entryFromCall c
  obtain ⟨_, a, aLen, aTrace⟩ := NativePath.ofSeedAccess proof.save
  obtain ⟨_, b, bLen, bTrace⟩ := NativePath.ofSeedAccess proof.pointers
  obtain ⟨_, d, dLen, dTrace⟩ := NativePath.ofSeedAccess proof.snapshot
  obtain ⟨_, e, eLen, eTrace⟩ := NativePath.ofSeedAccess proof.neutral
  obtain ⟨_, f, fLen, fTrace⟩ := NativePath.ofSeedAccess proof.index
  rw [aTrace] at a aLen
  rw [bTrace] at b bLen
  rw [dTrace] at d dLen
  rw [eTrace] at e eLen
  rw [fTrace] at f fLen
  exact ⟨a.append (b.append (d.append (e.append f))), a.append b,
    by rw [entryEvents, List.length_append, List.length_append, List.length_append, List.length_append,
      aLen, bLen, dLen, eLen, fLen]; decide +kernel⟩

private theorem shadowBase {base : Val} (c : Call base) :
    (mulPointerReady c.cpu).regs.get .rsp + 256#64 = (snapshot c.cpu).base := by
  have saved := mulSavedControl c.cpu c.live
  have ptr := mulPointersControl (mulSaved c.cpu) saved.2.2.2.2
  rw [show (mulPointerReady c.cpu).regs.get .rsp = _ from ptr.2.1, saved.2.1]
  unfold callerStack snapshot slice stackRegion
  bv_omega

private theorem snapshotDisjoint {base : Val} (c : Call base) :
    SnapshotSourceDisjoint (mulPointerReady c.cpu) .rsi 256 16 := by
  intro i j
  have saved := mulSavedControl c.cpu c.live
  have ptr := mulPointersControl (mulSaved c.cpu) saved.2.2.2.2
  rw [show (mulPointerReady c.cpu).regs.get .rsi = _ from ptr.2.2.2.1, saved.2.2.1,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  change 8 * i.val ≤ ((inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val) -
    ((mulPointerReady c.cpu).regs.get .rsp + 256#64)).toNat
  rw [shadowBase c]
  let p := (inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
  have pin := caller_region_contains_offset _ c.inputFits (8 * i.val + j.val) (by
    have := i.isLt; have := j.isLt; change _ < 128; omega)
  have outside : ¬(snapshot c.cpu).Contains p := by
    intro h
    have stack := slice_inside c.stackValid (by change 1104 ≤ 1160; decide) (by decide) p h
    exact c.stackShared p stack (.inr (.inr (.inr (.inr pin))))
  have delta := caller_outside_delta _ (snapshotValid c) p outside
  have bound := i.isLt
  change 128 ≤ _ at delta
  exact Nat.le_trans (by omega : 8 * i.val ≤ 128) delta

private theorem addressByte (p : Val) (j : Nat) :
    p + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 (j % 8) =
      p + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

private theorem copiedPoint {base : Val} (c : Call base) {e : List Event}
    (before : NativePath base c.borrowed c.cpu e (mulPointerReady c.cpu)) :
    pointAt (mulBaseSaved c.cpu) (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base := by
  let t := mulPointerReady c.cpu
  have saved := mulSavedControl c.cpu c.live
  have ptr := mulPointersControl (mulSaved c.cpu) saved.2.2.2.2
  have memory := snapshotWords_effect t .rsi 256 16 ptr.2.2.2.2 (by decide) (snapshotDisjoint c) 16 (by decide)
  have basis : t.regs.get .rsi = (inputRegion c.cpu).base := ptr.2.2.2.1.trans saved.2.2.1
  apply Vector.ext
  intro j hj
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have word := writeWords_byte (byteView t.mem) (snapshot c.cpu).base (snapshotSourceWord t .rsi)
    16 (j / 8) k (by omega) (by decide)
  simp only [pointAt, Vector.getElem_ofFn]
  apply congrArg UInt8.ofBitVec
  change (byteView (mulBaseSaved c.cpu).mem).read8 _ = c.cpu.mem.read _
  rw [show byteView (mulBaseSaved c.cpu).mem = _ from memory, shadowBase c]
  rw [snapshotSourceWord, byteView_read64, read64_byte, show k.val = j % 8 from rfl,
    addressByte, basis, addressByte] at word
  rw [word]
  exact before.keepsNonWritable _ (c.sharedNotWritable (.inr (.inr (.inr (.inr
    (caller_region_contains_offset _ c.inputFits j hj))))))

private theorem savedNeutralView {base : Val} (c : Call base) :
    byteView (mulEntered c.cpu).mem = writeWords (byteView (mulBaseSaved c.cpu).mem)
      ((mulBaseSaved c.cpu).regs.get .rsp) neutralWordValue 16 := by
  have save := mulSavedControl c.cpu c.live
  have ptr := mulPointersControl (mulSaved c.cpu) save.2.2.2.2
  have copy := snapshotWords_keepsRegister (mulPointerReady c.cpu) .rsi 256 ptr.2.2.2.2 .rsp (by decide) 16
  have neutral := neutralPrefix_effect (mulBaseSaved c.cpu) 16 copy.2
  have index := mulIndex_effect (mulNeutral c.cpu) neutral.2.2
  rw [show (mulEntered c.cpu).mem = _ from index.1]
  exact neutral.1

private theorem copiedStack {base : Val} (c : Call base) :
    (mulBaseSaved c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 440#64 := by
  have save := mulSavedControl c.cpu c.live
  have ptr := mulPointersControl (mulSaved c.cpu) save.2.2.2.2
  have copy := snapshotWords_keepsRegister (mulPointerReady c.cpu) .rsi 256 ptr.2.2.2.2 .rsp (by decide) 16
  rw [show (mulBaseSaved c.cpu).regs.get .rsp = _ from copy.1, show (mulPointerReady c.cpu).regs.get .rsp = _ from ptr.2.1,
    save.2.1]
  unfold callerStack
  bv_omega

private theorem initialSnapshot {base : Val} (c : Call base) {e : List Event}
    (before : NativePath base c.borrowed c.cpu e (mulPointerReady c.cpu)) :
    pointAt (mulEntered c.cpu) (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base := by
  rw [← copiedPoint c before]
  apply pointAt_congr (snapshotValid c) rfl
  intro p hp
  have valid : (accumulatorRegion c.cpu).Valid := slice_valid c.stackValid (by change 848 ≤ 1160; decide) (by decide)
  have out : ¬(accumulatorRegion c.cpu).Contains p := fun h =>
    c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨h, hp⟩
  have delta := caller_outside_delta _ valid p out
  have acc : (accumulatorRegion c.cpu).base = (mulBaseSaved c.cpu).regs.get .rsp := by
    rw [copiedStack c]
    unfold accumulatorRegion Child.output Child.outputStart slice stackRegion
    bv_omega
  rw [acc] at delta
  change (byteView (mulEntered c.cpu).mem).read8 p = (byteView (mulBaseSaved c.cpu).mem).read8 p
  rw [savedNeutralView c]
  simp only [Arm64.Memory.read8, writeWords_outside _ _ _ 16 p delta]

private theorem initialAccumulator {base : Val} (c : Call base) :
    pointAt (mulEntered c.cpu) (accumulatorRegion c.cpu).base = neutralBytes := by
  have acc : (accumulatorRegion c.cpu).base = (mulBaseSaved c.cpu).regs.get .rsp := by
    rw [copiedStack c]
    unfold accumulatorRegion Child.output Child.outputStart slice stackRegion
    bv_omega
  apply Vector.ext
  intro j hj
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have word := writeWords_byte (byteView (mulBaseSaved c.cpu).mem) ((mulBaseSaved c.cpu).regs.get .rsp)
    neutralWordValue 16 (j / 8) k (by omega) (by decide)
  rw [show k.val = j % 8 from rfl, addressByte] at word
  simp only [pointAt, neutralBytes, Vector.getElem_ofFn]
  have bytes : (byteView (mulEntered c.cpu).mem).read8 ((accumulatorRegion c.cpu).base + BitVec.ofNat 64 j) =
      (neutralWordValue (j / 8)).extractLsb' (8 * (j % 8)) 8 := by rw [acc, savedNeutralView, word]
  rw [← Crypto.X86_64.byteView_read, bytes]
  exact (show ∀ i : Fin 128, UInt8.ofBitVec ((neutralWordValue (i.val / 8)).extractLsb' (8 * (i.val % 8)) 8) =
    (if i.val = 32 ∨ i.val = 64 then 1 else 0) by decide +kernel) ⟨j, hj⟩

structure StartResult {base : Val} (c : Call base) : Prop where
  path : NativePath base c.borrowed c.cpu (entryEvents c.cpu) (mulEntered c.cpu)
  count : (entryEvents c.cpu).length = 58
  inputs : RoundInputs c (mulEntered c.cpu) ⟨255, by decide⟩
  snapshot : pointAt (mulEntered c.cpu) (snapshot c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base
  zero : pointAt (mulEntered c.cpu) (accumulatorRegion c.cpu).base = neutralBytes
  saved : ∀ p, 384 ≤ (p - callerStack c.cpu 392#64).toNat →
    (mulEntered c.cpu).mem.read p = (pushedMemory c.cpu 6).read p

set_option maxHeartbeats 1900000 in
theorem startReplay {base : Val} (c : Call base) : StartResult c := by
  obtain ⟨path, before, count⟩ := startTrace c
  have entry := entryFromCall c
  have keep := callerPointEntry_frame c.cpu c.live
  refine ⟨path, count, ⟨entry.pc, ?_, entry.live, entry.counter, keep.scalar, keep.target⟩,
    initialSnapshot c before, initialAccumulator c, ?_⟩
  · rw [entry.stack]
    unfold callerStack
    bv_omega
  · intro p far
    have h := keep.cell p far
    rw [pointMul_savedMem c.cpu c.live] at h
    change some (_, (mulEntered c.cpu).mem.read p) = some (_, (pushedMemory c.cpu 6).read p) at h
    exact congrArg Prod.snd (Option.some.inj h)

end Crypto.Ed25519.PointMul.X86_64
