import Proofs.Ed25519PublicKey.RISCV64CallerPointOutput
import Proofs.Ed25519PublicKey.RISCV64PowerSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff caller_read_of_bytes)
open Crypto.Keccak256 (byteLength)

private theorem powerWord_fromText {s : CPU} {base : Addr} {off : Nat} {parcel : Array UInt8}
    (text : CallerText powerInstructions base 176 s)
    (pc : s.pc = base + BitVec.ofNat 64 off) (even : s.pc.toNat % 2 = 0)
    (within : off + 4 ≤ 176) (length : off + 4 ≤ byteLength powerInstructions)
    (size : parcel.size = 4)
    (bytes : ∀ j : Fin 4, (powerInstructions.flatMap Array.toList)[off + j.val]! = parcel[j.val]!) :
    FetchPlacement s.mem s.pc ∧
    ∀ j < parcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = parcel[j]!.toBitVec := by
  refine ⟨⟨even, ?_, ?_⟩, ?_⟩
  · rw [pc]
    exact text.ram.offset within (by decide)
  · rw [pc]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp text.exec _ (by omega)
  · intro j fit
    rw [size] at fit
    have value := text.loaded (off + j) (by omega)
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (bytes ⟨j, fit⟩))

private theorem powerText_sameMem {s t : CPU} {base : Addr}
    (text : CallerText powerInstructions base 176 s) (memory : t.mem = s.mem) :
    CallerText powerInstructions base 176 t := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j fit
    change UInt8.ofBitVec (t.mem.read8 _) = _
    rw [memory]
    exact text.loaded j fit
  · rw [memory]
    exact text.exec

private theorem probeLoad_events (s : CPU) :
    dataEvents powerProbeLoadCode s = [.read (((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5) .double] := by
  simp (config := {decide := true}) [powerProbeLoadCode, dataEvents,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]

private theorem shiftBytes (j : Fin 4) :
    (powerInstructions.flatMap Array.toList)[92 + j.val]! = powerShiftImage[j.val]! := by
  revert j
  decide +kernel

structure ExponentWordMemory (s : CPU) (p : Addr) : Prop where
  ram : RAMWindow p 8
  aligned : p.toNat % 8 = 0
  read : s.mem.canRead p 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerProbe_fromText {base : Addr} {s : CPU}
    (text : CallerText powerInstructions base 176 s)
    (pc : s.pc = base + 80#64) (baseEven : base.toNat % 2 = 0)
    (word : ExponentWordMemory s (((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5)) :
    PowerProbePlacement s := by
  let loaded := powerLoaded s
  let shifted := powerShifted s
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 80 baseEven (by decide)
  have split : powerInstructions.take 34 ++ powerProbeLoadImage ++ powerInstructions.drop 38 =
      powerInstructions := by decide +kernel
  have grant (a : Access) (seen : a ∈ dataEvents powerProbeLoadCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [probeLoad_events, List.mem_singleton] at seen
    subst a
    refine ⟨?_, word.ram⟩
    change (((((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5).toNat % 8 == 0) &&
      s.mem.canRead (((s.reg 9#5 >>> 6) <<< 3) + s.reg 18#5) 8) = true
    rw [word.aligned, word.read]
    rfl
  have load : SegmentAccess powerProbeLoadImage powerProbeLoadCode s loaded :=
    segmentFromLoadedText base (powerInstructions.take 34) powerProbeLoadImage (powerInstructions.drop 38)
      powerProbeLoadCode pc even (by rw [split]; exact text.loaded) 176 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (grant a h).1) (fun a h => (grant a h).2)
  have lp : loaded.pc = base + 92#64 := by
    change s.pc + 4#64 + 2#64 + 2#64 + 4#64 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have le : loaded.pc.toNat % 2 = 0 := by rw [lp]; exact forwardEven base 92 baseEven (by decide)
  have lm : loaded.mem = s.mem := rfl
  have fetch := powerWord_fromText (powerText_sameMem text lm) lp le (by decide) (by decide +kernel)
    rfl shiftBytes
  have sp : shifted.pc = base + 96#64 := by
    change loaded.pc + 4#64 = _
    rw [lp, BitVec.add_assoc]
    rfl
  have se : shifted.pc.toNat % 2 = 0 := by rw [sp]; exact forwardEven base 96 baseEven (by decide)
  have sm : shifted.mem = s.mem := lm
  have last := powerText_sameMem text sm
  have tail : powerInstructions.take 39 ++ powerProbeTailImage ++ powerInstructions.drop 41 =
      powerInstructions := by decide +kernel
  have noData : dataEvents powerProbeTailCode shifted = [] := rfl
  have finish : SegmentAccess powerProbeTailImage powerProbeTailCode shifted (exponentProbe s) :=
    segmentFromLoadedText base (powerInstructions.take 39) powerProbeTailImage (powerInstructions.drop 41)
      powerProbeTailCode sp se (by rw [tail]; exact last.loaded) 176 last.ram last.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
  exact ⟨load, fetch.1, fetch.2, finish⟩

private theorem latchBytes (j : Fin 4) :
    (powerInstructions.flatMap Array.toList)[116 + j.val]! = powerBranchParcel[j.val]! := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
theorem powerLatch_fromText {base : Addr} {s : CPU}
    (text : CallerText powerInstructions base 176 s) (pc : s.pc = base + 114#64)
    (baseEven : base.toNat % 2 = 0) : PowerLatchPlacement s := by
  let next := powerDecremented s
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact forwardEven base 114 baseEven (by decide)
  have split : powerInstructions.take 45 ++ powerDecrementImage ++ powerInstructions.drop 46 =
      powerInstructions := by decide +kernel
  have noData : dataEvents powerDecrementCode s = [] := rfl
  have step : SegmentAccess powerDecrementImage powerDecrementCode s next :=
    segmentFromLoadedText base (powerInstructions.take 45) powerDecrementImage (powerInstructions.drop 46)
      powerDecrementCode pc even (by rw [split]; exact text.loaded) 176 text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
      (fun a h => by rw [noData] at h; exact False.elim (List.not_mem_nil h))
  have p : next.pc = base + 116#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have e : next.pc.toNat % 2 = 0 := by rw [p]; exact forwardEven base 116 baseEven (by decide)
  have m : next.mem = s.mem := rfl
  have fetch := powerWord_fromText (powerText_sameMem text m) p e (by decide) (by decide +kernel)
    rfl latchBytes
  exact ⟨step, e, fetch.1, fetch.2⟩

end Crypto.Ed25519.PublicKey.RISCV64
