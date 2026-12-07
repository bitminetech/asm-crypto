import Proofs.P256PointLoad.X86PairedArithmetic
import Proofs.P256PointLoad.X86PairedReject
import Proofs.P256PointLoad.X86FinishTiming

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.ARM64 (setSlot)

set_option maxRecDepth 22000
set_option maxHeartbeats 11000000

private theorem parsed_agreement {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    parsedSlots a = parsedSlots b := by
  unfold parsedSlots
  rw [input_coordinate_congr same.key false, input_coordinate_congr same.key true]

private theorem finish_result {base : Val} {c : Invocation base} {s out : Cpu}
    (tag : c.cpu.mem.read (inputAt c.cpu).base = 4#8)
    (xBound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false < prime)
    (yBound : coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true < prime)
    (returned : Returned c.cpu s out)
    (code : out.regs.get .rax = if onCurve (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false)
      (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true) then 0#64 else 5#64)
    (output : output_bytes (byteView out.mem) (outputAt c.cpu).base =
      fieldBytes (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false) ++
      fieldBytes (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true) ++ fieldBytes 1) :
    OrdinaryReturn c out := by
  refine ⟨⟨s, returned⟩, ?_⟩
  rw [reference_at_bytes, byteView_read]
  by_cases valid : onCurve (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base false)
      (coordinateNumber (byteView c.cpu.mem) (inputAt c.cpu).base true) = true
  · rw [if_pos ⟨tag, xBound, yBound, valid⟩]
    exact ⟨code.trans (if_pos valid), output⟩
  · rw [if_neg (fun h => valid h.2.2.2)]
    exact code.trans (if_neg valid)

theorem paired {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events outA outB, LinkedReplay (family base) a.authority a.cpu events outA ∧ LinkedReplay (family base) b.authority b.cpu events outB ∧
      OrdinaryReturn a outA ∧ OrdinaryReturn b outB ∧ events.length ≤ 2000 := by
  by_cases tag : a.cpu.mem.read (inputAt a.cpu).base = 4#8
  · by_cases good : coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base false < prime ∧
        coordinateNumber (byteView a.cpu.mem) (inputAt a.cpu).base true < prime
    · obtain ⟨prefixTrace, s, t, readA, readB, entryA, entryB, pcA, pcB, valuesA, valuesB, prefixBound⟩ :=
        paired_accepted same tag good.1 good.2
      have initialized : PairedArithmetic a b s t (parsedSlots a) prefixTrace :=
        ⟨readA, readB, entryA, entryB, valuesA, (parsed_agreement same).symm ▸ valuesB⟩
      obtain ⟨computed, computedA, computedB, historyA, historyB, readyA, readyB, finishA, finishB, dataA, dataB, fuel⟩ :=
        paired_compute same initialized pcA pcB prefixBound
      obtain ⟨pathA, restoredA, codeA, resultA⟩ := return_coordinates_observed historyA readyA finishA dataA
      obtain ⟨pathB, restoredB, codeB, resultB⟩ := return_coordinates_observed historyB readyB finishB dataB
      have traces := return_public same readyA readyB finishA finishB dataA dataB restoredA.live restoredB.live
      have codeBeq := codeB
      have outputBeq := resultB
      rw [input_coordinate_congr same.key false, input_coordinate_congr same.key true] at codeBeq outputBeq
      have matchTag := input_tag_congr same.key
      simp only [byteView_read] at matchTag
      have tagB := matchTag ▸ tag
      have xRange := input_coordinate_congr same.key false ▸ good.1
      have yRange := input_coordinate_congr same.key true ▸ good.2
      rw [List.append_assoc, ← traces] at pathB
      refine ⟨_, _, _, ?_, pathB, finish_result tag good.1 good.2 restoredA codeA resultA,
        finish_result tagB xRange yRange restoredB codeBeq outputBeq, ?_⟩
      · simpa only [List.append_assoc] using pathA
      · have bound := finish_trace_bound computedA
        simp only [List.length_append] at bound ⊢
        omega
    · exact paired_bad_range same tag good
  · exact paired_bad_tag same tag

end Crypto.P256.PointLoad.X86_64
