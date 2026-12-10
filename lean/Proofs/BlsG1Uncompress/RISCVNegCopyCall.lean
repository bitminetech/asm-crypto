import Proofs.BlsG1Uncompress.RISCVNegCopy
import Proofs.BlsG1Uncompress.RISCVNegStandardCall

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

def negCopied (s : CPU) : CPU := runCopy (execute negCopySetup s) 6

structure NegCopyAccess (s : CPU) : Prop where
  sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6).Valid
  destValid : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid
  separate : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
    (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6)
  readWords : ∀ n < 6, (Access.read (s.reg 2#5 + 48#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  writeWords : ∀ n < 6, (Access.write (s.reg 2#5 + 144#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true


theorem neg_copy_access (base : Addr) (s : CPU)
    (upper : (s.reg 2#5).toNat + 192 ≤ 2^64)
    (aligned : (s.reg 2#5).toNat % 16 = 0)
    (source : Crypto.BlsFpAdd.RISCV64.Standard.Readable ⟨s.reg 2#5 + 48#64, 48⟩ s.mem)
    (writeDest : ∀ p, (Crypto.Baseline.Region.mk (s.reg 2#5 + 144#64) 48).Contains p → s.mem.canWrite p 1 = true) :
    NegCopyAccess s := by
  have regs := neg_standard_entered base s
  have geo := neg_standard_geometry base s upper
  have align := neg_standard_alignment base s aligned upper
  have src : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6).Valid := by
    simpa only [Crypto.BlsFp12Conjugate.copiedRegion, regs.2.2.2.2.1] using geo.2.1
  have dst : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Valid := by
    simpa only [Crypto.BlsFp12Conjugate.copiedRegion, regs.2.2.2.1] using geo.1
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 144#64) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 48#64) 6) := by
    have symmetric : (Crypto.Baseline.Region.mk ((negStandardEntered base s).reg 10#5) 48).Disjoint
        (Crypto.Baseline.Region.mk ((negStandardEntered base s).reg 11#5) 48) := by
      intro p hit; exact geo.2.2 p ⟨hit.2, hit.1⟩
    simpa only [Crypto.BlsFp12Conjugate.copiedRegion, regs.2.2.2.1, regs.2.2.2.2.1] using symmetric
  have sa : (s.reg 2#5 + 48#64).toNat % 8 = 0 := by simpa only [regs.2.2.2.2.1] using align.2
  have da : (s.reg 2#5 + 144#64).toNat % 8 = 0 := by simpa only [regs.2.2.2.1] using align.1
  refine ⟨src, dst, apart, ?_, ?_⟩
  · intro n hn
    exact neg_read_grant (r := ⟨s.reg 2#5 + 48#64, 48⟩) source sa (8*n) (by omega) (by change 8*n+8 ≤ 48; omega)
  · intro n hn
    exact neg_write_grant (r := ⟨s.reg 2#5 + 144#64, 48⟩) dst writeDest da (8*n) (by omega) (by change 8*n+8 ≤ 48; omega)

theorem neg_copy_call_trace {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (pcS : s.pc = base + 0x14a#64) (pcT : t.pc = base + 0x14a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (accessS : NegCopyAccess s) (accessT : NegCopyAccess t)
    (hs : NegLocal (negStandardTarget base) (negStandardEntered base (negCopied s)))
    (ht : NegLocal (negStandardTarget base) (negStandardEntered base (negCopied t))) :
    ∃ events outS outT,
      events.length ≤ 5300 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (memoryWords outS (s.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords s (s.reg 2#5 + 48#64)).bytes ∧
      (memoryWords outT (t.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords t (t.reg 2#5 + 48#64)).bytes ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = negStandardResume base &&& ~~~(1#64) ∧ outT.pc = negStandardResume base &&& ~~~(1#64) ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      outS = Crypto.AES128CTR.RISCV64.runDecoded Crypto.BlsFpNeg.RISCV64.Standard.Actual.genericCode (negStandardEntered base (negCopied s)) ∧
      outT = Crypto.AES128CTR.RISCV64.runDecoded Crypto.BlsFpNeg.RISCV64.Standard.Actual.genericCode (negStandardEntered base (negCopied t)) := by
  have ps := neg_copy_copy_positions base s pcS accessS.sourceValid accessS.destValid accessS.separate
  have pt := neg_copy_copy_positions base t pcT accessT.sourceValid accessT.destValid accessT.separate
  have ds := neg_copy_loop_grants s accessS.sourceValid accessS.destValid accessS.separate accessS.readWords accessS.writeWords
  have dt := neg_copy_loop_grants t accessT.sourceValid accessT.destValid accessT.separate accessT.readWords accessT.writeWords
  obtain ⟨a, aLen, preS, preT⟩ := neg_copy_copy_paired s t pcS pcT imageS imageT entryS entryT same ps.1 pt.1 ds dt
  obtain ⟨is, es⟩ := preS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := preT.keeps_code imageT entryT
  have copiedStack : (negCopied s).reg 2#5 = (negCopied t).reg 2#5 := ps.2.2.trans (stack.trans pt.2.2.symm)
  obtain ⟨b, outS, outT, bLen, pathS, pathT, valS, valT, statusS, statusT, retS, retT, spS, spT, outputS, outputT, identityS, identityT⟩ :=
    neg_standard_call_trace member ps.2.1 pt.2.1 is it es et hs ht copiedStack
  have ws := neg_copied_root_words s accessS.sourceValid accessS.destValid accessS.separate
  have wt := neg_copied_root_words t accessT.sourceValid accessT.destValid accessT.separate
  rw [ps.2.2, ws] at valS
  rw [pt.2.2, wt] at valT
  have runS : ExtendedReplay base polyChildren scalarChildren s a (negCopied s) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have runT : ExtendedReplay base polyChildren scalarChildren t a (negCopied t) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  exact ⟨_, outS, outT, (by simp only [List.length_append]; omega), runS.append pathS, runT.append pathT, valS, valT, statusS, statusT, retS, retT,
    spS.trans ps.2.2, spT.trans pt.2.2, outputS.trans (neg_copy_saved_output s), outputT.trans (neg_copy_saved_output t), identityS, identityT⟩

end Crypto.BlsG1Uncompress.RISCV64
