import Proofs.X25519.ARM64InverseTiming
import Proofs.X25519.ARM64ReductionTiming
import Proofs.X25519.ARM64LinkedBoundary

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Ed25519.Freeze.ARM64 (outputWords)
open Crypto.X25519.Add (FieldElement)

theorem InvokedInverse.paired {base : BitVec 64} {s t outS outT : Arm64.State}
    (x : InvokedInverse base s outS) (y : InvokedInverse base t outT)
    (same : PublicRegisters [] s t) : PairedReplay base s t outS outT := by
  obtain ⟨a, _, prepA, callA, bodyA⟩ := x.path
  obtain ⟨b, _, prepB, callB, bodyB⟩ := y.path
  obtain ⟨prepTrace, agreed, arguments⟩ := paired_prepare prepA prepB same
  have allowed := checkStraightLine_permitted (prepare_checked invertSite)
  have prep : PairedReplay base s t a b :=
    ⟨_, LinkedReplay.ofLocal prepA .ladder allowed, prepTrace ▸ LinkedReplay.ofLocal prepB .ladder allowed⟩
  have call := paired_call callA callB agreed
  have actualA := replay_state prepA
  have actualB := replay_state prepB
  subst a b
  let startS := swapPrepared invertSite s
  let startT := swapPrepared invertSite t
  let ca : Invert.ARM64.LadderTiming.EntryView (invertBase base) :=
    ⟨startS, x.enteredPC, bodyA.running, (swapPrepared_memory invertSite s).symm ▸ x.initialImages.caller,
      (swapPrepared_memory invertSite s).symm ▸ x.initialImages.callee,
      (swapPrepared_memory invertSite s).symm ▸ x.initialImages.exponent, x.initialRegions⟩
  let cb : Invert.ARM64.LadderTiming.EntryView (invertBase base) :=
    ⟨startT, y.enteredPC, bodyB.running, (swapPrepared_memory invertSite t).symm ▸ y.initialImages.caller,
      (swapPrepared_memory invertSite t).symm ▸ y.initialImages.callee,
      (swapPrepared_memory invertSite t).symm ▸ y.initialImages.exponent, y.initialRegions⟩
  have inputs : PublicRegisters [0, 1, 30] ca.cpu cb.cpu := arguments
  have events := Invert.ARM64.LadderTiming.boundary_events_public ca cb inputs
  change Invert.ARM64.boundaryEvents startS = Invert.ARM64.boundaryEvents startT at events
  have pathB : LinkedReplay base startT (Invert.ARM64.boundaryEvents startS) outT := by
    rw [events]
    exact LinkedReplay.ofInverse bodyB
  exact prep.append (call.append ⟨_, LinkedReplay.ofInverse bodyA, pathB⟩)

theorem AffineRun.paired {base : BitVec 64} {s t outS outT : Arm64.State}
    (x : AffineRun base s outS) (y : AffineRun base t outT) (same : PublicRegisters [] s t) :
    PairedReplay base s t outS outT := by
  obtain ⟨a, ma, invA, mulA, _, _, _, loadA, reduceA⟩ := x.path
  obtain ⟨b, mb, invB, mulB, _, _, _, loadB, reduceB⟩ := y.path
  have inversion := invA.paired invB same
  have beforeMul : PublicRegisters [] a b :=
    ⟨invA.pc.trans invB.pc.symm, invA.sp.trans (same.stack.trans invB.sp.symm), by simp⟩
  have multiply := mulA.paired mulB beforeMul
  obtain ⟨_, _, _, _, _, effectA, _⟩ := mulA.lowered
  obtain ⟨_, _, _, _, _, effectB, _⟩ := mulB.lowered
  have beforeLoad : PublicRegisters [] ma mb :=
    ⟨mulA.returned.trans mulB.returned.symm, effectA.sp.trans (beforeMul.stack.trans effectB.sp.symm), by simp⟩
  obtain ⟨read, beforeReduce⟩ := PairedReplay.ofLocal loadA loadB .ladder
    (checkStraightLine_permitted load_replay_bytes) beforeLoad (by decide +kernel) (by decide +kernel)
  exact inversion.append (multiply.append (read.append (paired_reduction reduceA reduceB beforeReduce)))

theorem FinishRun.paired {base : BitVec 64} {s t outS outT : Arm64.State} {lastS lastT : Bool}
    (x : FinishRun base s outS lastS) (y : FinishRun base t outT lastT) (same : PublicRegisters [] s t) :
    PairedReplay base s t outS outT := by
  obtain ⟨_, maskA⟩ := x.maskPath
  obtain ⟨_, maskB⟩ := y.maskPath
  obtain ⟨a, swapA, affineA⟩ := x.path
  obtain ⟨b, swapB, affineB⟩ := y.path
  obtain ⟨masks, maskPublic⟩ := PairedReplay.ofLocal maskA maskB .ladder
    (checkStraightLine_permitted final_mask_replay_bytes) same (by decide +kernel) (by decide +kernel)
  have swaps := swapA.paired swapB maskPublic
  have next : PublicRegisters [] a b :=
    ⟨swapA.pc.trans swapB.pc.symm, swapA.sp.trans (maskPublic.stack.trans swapB.sp.symm), by simp⟩
  exact masks.append (swaps.append (affineA.paired affineB next))

private theorem LoopRun.last_bit {base : BitVec 64} {s out : Arm64.State} {scalar n : Nat}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) :
    out.readReg64 .x22 = BitVec.ofNat 64 last.toNat := by
  induction run with
  | last last => exact last.previousBit
  | more _ _ _ ih => exact ih

theorem BodyRun.paired {base : BitVec 64} {s t outS outT : Arm64.State}
    {scalarA scalarB uA uB : FieldElement} (x : BodyRun base s outS scalarA uA)
    (y : BodyRun base t outT scalarB uB) (readyS : BodyReady base s scalarA uA)
    (readyT : BodyReady base t scalarB uB) (same : PublicRegisters [21] s t)
    (dest : s.readReg64 .x20 = t.readReg64 .x20)
    (disclosed : referenceStatus scalarA uA = referenceStatus scalarB uB) :
    PairedReplay base s t outS outT := by
  obtain ⟨a, ra, _, loopA, endA, outputA⟩ := x.path
  obtain ⟨b, rb, _, loopB, endB, outputB⟩ := y.path
  obtain ⟨rounds, atEnd⟩ := loopA.paired loopB same
  have final := endA.paired endB ⟨atEnd.pc, atEnd.stack, by simp⟩
  have bitA := loopA.last_bit
  have bitB := loopB.last_bit
  obtain ⟨pcA, spA, dstA, liveA⟩ := endA.state bitA
  obtain ⟨pcB, spB, dstB, liveB⟩ := endB.state bitB
  have addressA := dstA.trans loopA.keeps_destination
  have addressB := dstB.trans loopB.keeps_destination
  have bottom := spA.trans (atEnd.stack.trans spB.symm)
  have sameDest := addressA.trans (dest.trans addressB.symm)
  have writeA (i : Fin 4) :
      ra.mem.canWrite (ra.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [addressA, endA.keeps_write bitA, loopA.keeps_write]
    exact readyS.destinationWrite i
  have writeB (i : Fin 4) :
      rb.mem.canWrite (rb.readReg64 .x20 + BitVec.ofNat 64 (i.val * 8)) 8 = true := by
    rw [addressB, endB.keeps_write bitB, loopB.keeps_write]
    exact readyT.destinationWrite i
  have zero : zeroProbe (outputWords ra) = 0#64 ↔ zeroProbe (outputWords rb) = 0#64 := by
    rw [zeroProbe_eq_zero, zeroProbe_eq_zero, endA.correct (loopA.decoded_refines readyS.initial),
      endB.correct (loopB.decoded_refines readyT.initial), ← referenceStatus_zero_iff,
      ← referenceStatus_zero_iff, disclosed]
  obtain ⟨_, _, ca⟩ := endA.path
  obtain ⟨_, _, cb⟩ := endB.path
  have observation := outcome_events_agree pcA pcB bottom sameDest ca.loaded cb.loaded liveA liveB writeA writeB zero
  have output : PairedReplay base ra rb outS outT :=
    ⟨_, LinkedReplay.ofLocal outputA .ladder (output_forms _),
      observation ▸ LinkedReplay.ofLocal outputB .ladder (output_forms _)⟩
  exact rounds.append (final.append output)

end Crypto.X25519.Ladder.ARM64
