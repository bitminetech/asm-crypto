import Proofs.BlsG1Uncompress.RISCVNegStandardGrants
import Proofs.BlsG1Uncompress.RISCVNegStandardResult
import Proofs.BlsG1Uncompress.RISCVExtendedReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (EntryPublic genericCode)
open Crypto.AES128CTR.RISCV64 (runDecoded)


theorem neg_entered_saved_output (base : Addr) (s : CPU) :
    (negStandardEntered base s).reg 18#5 = s.reg 18#5 := by
  have setup : (Crypto.BlsFp2Sgn0.RISCV64.execute negStandardSetup s).reg 18#5 = s.reg 18#5 := by
    exact Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel)
  have put (u : CPU) : ({u.put 1#5 (negStandardResume base) with pc := negStandardTarget base} : CPU).reg 18#5 = u.reg 18#5 := by
    simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  unfold negStandardEntered
  rw [put, setup]

theorem neg_call_saved_output (base : Addr) (s : CPU) :
    (runDecoded genericCode (negStandardEntered base s)).reg 18#5 = s.reg 18#5 := by
  rw [standard_neg_saved _ 18#5 (by decide), neg_entered_saved_output]

theorem neg_standard_public (base : Addr) (s t : CPU)
    (stack : s.reg 2#5 = t.reg 2#5) : EntryPublic (negStandardEntered base s) (negStandardEntered base t) := by
  have left := neg_standard_entered base s
  have right := neg_standard_entered base t
  exact ⟨left.1.trans right.1.symm,
    left.2.2.2.1.trans ((congrArg (fun x => x + 144#64) stack).trans right.2.2.2.1.symm),
    left.2.2.2.2.1.trans ((congrArg (fun x => x + 48#64) stack).trans right.2.2.2.2.1.symm),
    left.2.1.trans right.2.1.symm, left.2.2.1.trans (stack.trans right.2.2.1.symm)⟩

theorem neg_standard_paired_call {base : Addr} {s t : CPU}
    (hs : NegLocal (negStandardTarget base) (negStandardEntered base s))
    (ht : NegLocal (negStandardTarget base) (negStandardEntered base t))
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ events,
      events.length ≤ 5000 ∧ Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions (negStandardTarget base)
        (negStandardEntered base s) events (runDecoded genericCode (negStandardEntered base s)) ∧
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions (negStandardTarget base)
        (negStandardEntered base t) events (runDecoded genericCode (negStandardEntered base t)) ∧
      (memoryWords (runDecoded genericCode (negStandardEntered base s)) (s.reg 2#5 + 48#64)).value =
        Crypto.BlsFpNeg.ethlibReference (memoryWords s (s.reg 2#5 + 144#64)).bytes ∧
      (memoryWords (runDecoded genericCode (negStandardEntered base t)) (t.reg 2#5 + 48#64)).value =
        Crypto.BlsFpNeg.ethlibReference (memoryWords t (t.reg 2#5 + 144#64)).bytes ∧
      (runDecoded genericCode (negStandardEntered base s)).reg 10#5 = 0#64 ∧
      (runDecoded genericCode (negStandardEntered base t)).reg 10#5 = 0#64 ∧
      (runDecoded genericCode (negStandardEntered base s)).pc = negStandardResume base &&& ~~~(1#64) ∧
      (runDecoded genericCode (negStandardEntered base t)).pc = negStandardResume base &&& ~~~(1#64) ∧
      (runDecoded genericCode (negStandardEntered base s)).reg 2#5 = s.reg 2#5 ∧
      (runDecoded genericCode (negStandardEntered base t)).reg 2#5 = t.reg 2#5 := by
  let left := neg_local_actual hs
  let right := neg_local_actual ht
  obtain ⟨events, eventsLen, runS, runT, _, _, retS, retT, spS, spT, statusS, statusT, _, _⟩ :=
    standard_neg_paired left right (neg_standard_public base s t stack)
  have vS := standard_neg_value left
  have vT := standard_neg_value right
  have regsS := neg_standard_entered base s
  have regsT := neg_standard_entered base t
  have memS : memoryWords (negStandardEntered base s) = memoryWords s := by
    funext p; unfold memoryWords; rw [regsS.2.2.2.2.2]
  have memT : memoryWords (negStandardEntered base t) = memoryWords t := by
    funext p; unfold memoryWords; rw [regsT.2.2.2.2.2]
  rw [regsS.2.2.2.2.1, regsS.2.2.2.1, memS] at vS
  rw [regsT.2.2.2.2.1, regsT.2.2.2.1, memT] at vT
  exact ⟨events, eventsLen, runS, runT, vS, vT, statusS, statusT, by simpa only [regsS.2.1] using retS,
    by simpa only [regsT.2.1] using retT, spS.trans regsS.2.2.1, spT.trans regsT.2.2.1⟩


theorem neg_standard_call_trace {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (pcS : s.pc = base + 0x166#64) (pcT : t.pc = base + 0x166#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s)
    (entryT : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base t)
    (hs : NegLocal (negStandardTarget base) (negStandardEntered base s))
    (ht : NegLocal (negStandardTarget base) (negStandardEntered base t))
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ events outS outT,
      events.length ≤ 5200 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (memoryWords outS (s.reg 2#5 + 48#64)).value =
        Crypto.BlsFpNeg.ethlibReference (memoryWords s (s.reg 2#5 + 144#64)).bytes ∧
      (memoryWords outT (t.reg 2#5 + 48#64)).value =
        Crypto.BlsFpNeg.ethlibReference (memoryWords t (t.reg 2#5 + 144#64)).bytes ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = negStandardResume base &&& ~~~(1#64) ∧ outT.pc = negStandardResume base &&& ~~~(1#64) ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS = runDecoded genericCode (negStandardEntered base s) ∧ outT = runDecoded genericCode (negStandardEntered base t) := by
  obtain ⟨a, aLen, preS, preT⟩ := neg_standard_entry_trace s t pcS pcT imageS imageT entryS entryT
  obtain ⟨b, bLen, runS, runT, valueS, valueT, statusS, statusT, returnS, returnT, stackS, stackT⟩ :=
    neg_standard_paired_call hs ht stack
  have pathS : ExtendedReplay base polyChildren scalarChildren s (a ++ b) (runDecoded genericCode (negStandardEntered base s)) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed
      (StandardMixedReplay.poly preS.linked (StandardMixedReplay.scalar member runS (StandardMixedReplay.nil _))) (ExtendedReplay.nil _)
  have pathT : ExtendedReplay base polyChildren scalarChildren t (a ++ b) (runDecoded genericCode (negStandardEntered base t)) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed
      (StandardMixedReplay.poly preT.linked (StandardMixedReplay.scalar member runT (StandardMixedReplay.nil _))) (ExtendedReplay.nil _)
  exact ⟨_, _, _, (by simp only [List.length_append]; omega), pathS, pathT, valueS, valueT, statusS, statusT, returnS, returnT, stackS, stackT, neg_call_saved_output base s, neg_call_saved_output base t, rfl, rfl⟩

end Crypto.BlsG1Uncompress.RISCV64
