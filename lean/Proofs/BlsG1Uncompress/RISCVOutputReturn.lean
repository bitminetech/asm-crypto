import Proofs.BlsG1Uncompress.RISCVOutputReplay
import Proofs.BlsG1Uncompress.RISCVReturnReplay
import Proofs.BlsG1Uncompress.RISCVExtendedReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

def outputCopied (s : CPU) : CPU := runCopy (execute outputSetup s) 18

structure OutputCopyAccess (s : CPU) : Prop where
  sourceValid : (copiedRegion (s.reg 2#5) 18).Valid
  destValid : (copiedRegion (s.reg 18#5) 18).Valid
  separate : (copiedRegion (s.reg 18#5) 18).Disjoint (copiedRegion (s.reg 2#5) 18)
  readWords : ∀ n < 18, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  writeWords : ∀ n < 18, (Access.write (s.reg 18#5 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  frame : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true

theorem output_return_paired {base : Addr} {s t : CPU}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (pcS : s.pc = base + 0x192#64) (pcT : t.pc = base + 0x192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (stack : s.reg 2#5 = t.reg 2#5)
    (accessS : OutputCopyAccess s) (accessT : OutputCopyAccess t) :
    ∃ events,
      events.length ≤ 300 ∧ ExtendedReplay base polyChildren scalarChildren s events (returned true (outputCopied s)) ∧
      ExtendedReplay base polyChildren scalarChildren t events (returned true (outputCopied t)) ∧
      (∀ coordinate : Fin 3,
        (Crypto.BlsFpNeg.ARM64.readWords (returned true (outputCopied s)).mem
          (s.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
        (Crypto.BlsFpNeg.ARM64.readWords s.mem
          (s.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes) ∧
      (∀ coordinate : Fin 3,
        (Crypto.BlsFpNeg.ARM64.readWords (returned true (outputCopied t)).mem
          (t.reg 18#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes =
        (Crypto.BlsFpNeg.ARM64.readWords t.mem
          (t.reg 2#5 + BitVec.ofNat 64 (48 * coordinate.val))).bytes) ∧
      (returned true (outputCopied s)).reg 10#5 = 0#64 ∧
      (returned true (outputCopied t)).reg 10#5 = 0#64 ∧
      (returned true (outputCopied s)).reg 2#5 = s.reg 2#5 + 320#64 ∧
      (returned true (outputCopied t)).reg 2#5 = t.reg 2#5 + 320#64 ∧
      RestoredSlots (s.reg 2#5) (returned true (outputCopied s)) ∧
      RestoredSlots (t.reg 2#5) (returned true (outputCopied t)) := by
  have ps := output_copy_positions base s pcS accessS.sourceValid accessS.destValid accessS.separate
  have pt := output_copy_positions base t pcT accessT.sourceValid accessT.destValid accessT.separate
  have ds := output_loop_grants s accessS.sourceValid accessS.destValid accessS.separate accessS.readWords accessS.writeWords
  have dt := output_loop_grants t accessT.sourceValid accessT.destValid accessT.separate accessT.readWords accessT.writeWords
  obtain ⟨a, aLen, frontS, frontT⟩ := output_copy_paired s t pcS pcT imageS imageT entryS entryT same ps.1 pt.1 ds dt
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have spS : (outputCopied s).reg 2#5 = s.reg 2#5 := ps.2.2
  have spT : (outputCopied t).reg 2#5 = t.reg 2#5 := pt.2.2
  have frameS : ∀ slot ∈ frameSlots, (Access.read ((outputCopied s).reg 2#5 + savedOffset 208 slot) .double).permitted (outputCopied s).mem = true := by
    intro slot hit
    rw [spS]; exact frontS.keeps_access _ (accessS.frame slot hit)
  have frameT : ∀ slot ∈ frameSlots, (Access.read ((outputCopied t).reg 2#5 + savedOffset 208 slot) .double).permitted (outputCopied t).mem = true := by
    intro slot hit
    rw [spT]; exact frontT.keeps_access _ (accessT.frame slot hit)
  obtain ⟨b, bLen, tailS, tailT⟩ := finish_paired true (outputCopied s) (outputCopied t)
    ps.2.1 pt.2.1 (ps.2.2.trans (stack.trans pt.2.2.symm)) is it es et frameS frameT
  have pathS : ExtendedReplay base polyChildren scalarChildren s (a ++ b) (returned true (outputCopied s)) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly (frontS.linked.append tailS.linked) (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have pathT : ExtendedReplay base polyChildren scalarChildren t (a ++ b) (returned true (outputCopied t)) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly (frontT.linked.append tailT.linked) (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  refine ⟨_, (by simp only [List.length_append]; omega), pathS, pathT, ?_, ?_, (returned_effect true _).1, (returned_effect true _).1, ?_, ?_,
    restored_slots true (outputCopied s) spS, restored_slots true (outputCopied t) spT⟩
  · intro coordinate
    rw [(returned_effect true _).2.2]
    exact output_coordinate s accessS.sourceValid accessS.destValid accessS.separate coordinate
  · intro coordinate
    rw [(returned_effect true _).2.2]
    exact output_coordinate t accessT.sourceValid accessT.destValid accessT.separate coordinate
  · rw [(returned_effect true _).2.1, spS]
  · rw [(returned_effect true _).2.1, spT]

end Crypto.BlsG1Uncompress.RISCV64
