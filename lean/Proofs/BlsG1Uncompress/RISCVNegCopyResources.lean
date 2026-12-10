import Proofs.BlsG1Uncompress.RISCVNegInputFrame
import Proofs.BlsG1Uncompress.RISCVNegStandardResources

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)

theorem neg_copy_resources (base : Addr) (s : CPU) (h : NegStandardResources base s) : NegCopyAccess s := by
  have geo := neg_standard_geometry base s h.upper
  have regs := neg_standard_entered base s
  have valid : (Crypto.Baseline.Region.mk (s.reg 2#5 + 48#64) 48).Valid := by
    simpa only [regs.2.2.2.2.1] using geo.2.1
  exact neg_copy_access base s h.upper h.stackAlign ⟨valid, h.sourceRead⟩ h.destWrite

theorem neg_after_copy_caller {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (hs : NegStandardResources base s) (ht : NegStandardResources base t)
    (pcS : s.pc = base + 0x14a#64) (pcT : t.pc = base + 0x14a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (boundS : (memoryWords s (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus)
    (boundT : (memoryWords t (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    NegLocal (negStandardTarget base) (negStandardEntered base (negCopied s)) ∧
    NegLocal (negStandardTarget base) (negStandardEntered base (negCopied t)) := by
  have accessS := neg_copy_resources base s hs
  have accessT := neg_copy_resources base t ht
  have ps := neg_copy_copy_positions base s pcS accessS.sourceValid accessS.destValid accessS.separate
  have pt := neg_copy_copy_positions base t pcT accessT.sourceValid accessT.destValid accessT.separate
  have ds := neg_copy_loop_grants s accessS.sourceValid accessS.destValid accessS.separate accessS.readWords accessS.writeWords
  have dt := neg_copy_loop_grants t accessT.sourceValid accessT.destValid accessT.separate accessT.readWords accessT.writeWords
  obtain ⟨a, aLen, preS, preT⟩ := neg_copy_copy_paired s t pcS pcT imageS imageT entryS entryT same ps.1 pt.1 ds dt
  have runS : ExtendedReplay base polyChildren scalarChildren s a (negCopied s) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have runT : ExtendedReplay base polyChildren scalarChildren t a (negCopied t) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly preT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have ws := neg_copied_root_words s accessS.sourceValid accessS.destValid accessS.separate
  have wt := neg_copied_root_words t accessT.sourceValid accessT.destValid accessT.separate
  change memoryWords (negCopied s) (s.reg 2#5 + 144#64) = _ at ws
  change memoryWords (negCopied t) (t.reg 2#5 + 144#64) = _ at wt
  have spS : (negCopied s).reg 2#5 = s.reg 2#5 := ps.2.2
  have spT : (negCopied t).reg 2#5 = t.reg 2#5 := pt.2.2
  have bs : (memoryWords (negCopied s) ((negCopied s).reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spS, ws]; exact boundS
  have bt : (memoryWords (negCopied t) ((negCopied t).reg 2#5 + 144#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spT, wt]; exact boundT
  exact ⟨neg_standard_placement (neg_standard_resources_after hs runS ps.2.2 bs),
    neg_standard_placement (neg_standard_resources_after ht runT pt.2.2 bt)⟩

theorem neg_copy_call_with_resources {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ scalarChildren)
    (pcS : s.pc = base + 0x14a#64) (pcT : t.pc = base + 0x14a#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5] s t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (hs : NegStandardResources base s) (ht : NegStandardResources base t)
    (boundS : (memoryWords s (s.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus)
    (boundT : (memoryWords t (t.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus) :
    ∃ events outS outT, events.length ≤ 5300 ∧
      ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      (memoryWords outS (s.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords s (s.reg 2#5 + 48#64)).bytes ∧
      (memoryWords outT (t.reg 2#5 + 48#64)).value = Crypto.BlsFpNeg.ethlibReference (memoryWords t (t.reg 2#5 + 48#64)).bytes ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = negStandardResume base &&& ~~~(1#64) ∧ outT.pc = negStandardResume base &&& ~~~(1#64) ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = s.reg 18#5 ∧ outT.reg 18#5 = t.reg 18#5 ∧
      Crypto.BlsFpNeg.ARM64.readWords outS.mem (s.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords s.mem (s.reg 2#5) ∧
      Crypto.BlsFpNeg.ARM64.readWords outT.mem (t.reg 2#5) = Crypto.BlsFpNeg.ARM64.readWords t.mem (t.reg 2#5) := by
  obtain ⟨left, right⟩ := neg_after_copy_caller (polyChildren := polyChildren) (scalarChildren := scalarChildren)
    hs ht pcS pcT imageS imageT entryS entryT same boundS boundT
  obtain ⟨ev, outS, outT, evLen, pathS, pathT, valS, valT, statusS, statusT, retS, retT, spS, spT, regS, regT, idS, idT⟩ :=
    neg_copy_call_trace member pcS pcT imageS imageT entryS entryT same stack
      (neg_copy_resources base s hs) (neg_copy_resources base t ht) left right
  have frameS := neg_copy_preserves_x (neg_copy_resources base s hs) hs.upper left
  have frameT := neg_copy_preserves_x (neg_copy_resources base t ht) ht.upper right
  rw [← idS] at frameS
  rw [← idT] at frameT
  exact ⟨ev, outS, outT, evLen, pathS, pathT, valS, valT, statusS, statusT, retS, retT, spS, spT, regS, regT, frameS, frameT⟩

end Crypto.BlsG1Uncompress.RISCV64
