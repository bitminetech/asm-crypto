import Proofs.Ed25519PublicKey.X86PointMulBoundaryTrace
import Proofs.Ed25519PublicKey.X86PointMulTrace
import Proofs.Ed25519PublicKey.X86CopyReturn

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Ed25519.PublicKey

set_option maxRecDepth 8192 in
private theorem lastRound_pc {base authority s q}
    (place : MulRoundPlacement base authority s) (data : MulRoundData authority s q)
    (counter : (mulAdded s).regs.get .r12 = 0#64) :
    (mulRound s).rip = ((base + 398#64) + 28#64) + 38#64 + 6#64 := by
  have mask := mulMasked_effect (mulAdded s) data.addedLive
  have ready : SelectLoopPlacement (mulMasked (mulAdded s)) (scalarSelected (mulAdded s)) :=
    ⟨mask.live, data.selectCanon, mask.cursor, mask.mask⟩
  have selected := selectPrefix_effect _ _ ready 16 (by decide)
  have finishPC : (mulSelected s).rip = ((base + 398#64) + 28#64) + 38#64 :=
    selected.pc.trans (congrArg (· + 38#64) (mask.pc.trans
      (congrArg (· + 28#64) (mulAdded_pc place.mask data.addedLive))))
  have finishIndex : (mulSelected s).regs.get .r12 = 0#64 :=
    selected.index.trans (mask.index.trans counter)
  have latch := (mulLatch_effect (mulSelected s) 0 selected.live finishIndex data.latchCanon).1
  exact latch.trans (congrArg (· + 6#64) finishPC)

set_option maxRecDepth 8192 in
theorem pointMul_linkedTracePublic_count {windows base a b s t} {q r : ExtendedPoint} {scalarS scalarT : Nat}
    (placeS : PointMulPlacement (imageBase windows base .pointMul) a s)
    (placeT : PointMulPlacement (imageBase windows base .pointMul) b t)
    (dataS : MulReferencePlacement a s q scalarS) (dataT : MulReferencePlacement b t r scalarT)
    (finalS : MulReturnMath s) (finalT : MulReturnMath t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (table : s.regs.get .rdx = t.regs.get .rdx) (output : s.regs.get .rdi = t.regs.get .rdi)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (scalar : ∀ n < 256, (mulAdded (mulPrefix s n)).regs.get .rbp = (mulAdded (mulPrefix t n)).regs.get .rbp) :
    ∃ es, LinkedReplay windows base a s es (mulReturned s) ∧
      LinkedReplay windows base b t es (mulReturned t) ∧ es.length ≤ 256 * 262848 + 256 := by
  obtain ⟨_, entryS, entryT, enteredSP, entryCount⟩ := pointMulEntry_linkedTracePublic_count placeS placeT pc sp table liveS liveT
  obtain ⟨⟨_, loopS, loopT, loopCount⟩, finishSP⟩ :=
    mulPrefix_linkedTracePublic_count placeS placeT dataS dataT enteredSP scalar 256 (by decide)
  have lastS := lastRound_pc (placeS.round 255) (dataS.data 255 (by decide)) (dataS.counter 255 (by decide))
  have lastT := lastRound_pc (placeT.round 255) (dataT.data 255 (by decide)) (dataT.counter 255 (by decide))
  have finishPC : (mulFinished s).rip = (mulFinished t).rip := lastS.trans lastT.symm
  have dst := finalS.target.trans (output.trans finalT.target.symm)
  obtain ⟨_, exitS, exitT, exitCount⟩ := pointMulFinish_linkedTracePublic_count placeS placeT finishPC finishSP dst finalS.live finalT.live
  exact ⟨_, (entryS.append loopS).append exitS, (entryT.append loopT).append exitT,
    by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem pointMul_linkedTracePublic {windows base a b s t} {q r : ExtendedPoint} {scalarS scalarT : Nat}
    (placeS : PointMulPlacement (imageBase windows base .pointMul) a s)
    (placeT : PointMulPlacement (imageBase windows base .pointMul) b t)
    (dataS : MulReferencePlacement a s q scalarS) (dataT : MulReferencePlacement b t r scalarT)
    (finalS : MulReturnMath s) (finalT : MulReturnMath t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (table : s.regs.get .rdx = t.regs.get .rdx) (output : s.regs.get .rdi = t.regs.get .rdi)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (scalar : ∀ n < 256, (mulAdded (mulPrefix s n)).regs.get .rbp = (mulAdded (mulPrefix t n)).regs.get .rbp) :
    ∃ es, LinkedReplay windows base a s es (mulReturned s) ∧
      LinkedReplay windows base b t es (mulReturned t) := by
  obtain ⟨es, ps, pt, _⟩ := pointMul_linkedTracePublic_count placeS placeT dataS dataT finalS finalT
    pc sp table output liveS liveT scalar
  exact ⟨es, ps, pt⟩

end Crypto.Ed25519.PublicKey.X86_64
