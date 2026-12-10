import Proofs.BlsG1Uncompress.RISCVSqrtDispatch
import Proofs.BlsG1Uncompress.RISCVReturnReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

theorem sqrt_reject_return_after {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = sqrtStandardResume base) (pcT : readyT.pc = sqrtStandardResume base)
    (badS : readyS.reg 10#5 = 10#64) (badT : readyT.reg 10#5 = 10#64)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 208 slot) .double).permitted t.mem = true) :
    ∃ events left right,
      events.length ≤ seen.length + 200 ∧ ExtendedReplay base polyChildren scalarChildren s events left ∧
      ExtendedReplay base polyChildren scalarChildren t events right ∧
      left.reg 10#5 = 10#64 ∧ right.reg 10#5 = 10#64 ∧
      left.reg 2#5 = s.reg 2#5 + 320#64 ∧ right.reg 2#5 = t.reg 2#5 + 320#64 ∧
      RestoredSlots (s.reg 2#5) left ∧ RestoredSlots (t.reg 2#5) right := by
  obtain ⟨front, beforeS, beforeT, frontLen, pathS, pathT, rejected, _, spS, spT, _, _⟩ :=
    sqrt_dispatch_after runS runT pcS pcT (badS.trans badT.symm) stackS stackT imageS imageT entryS entryT
  obtain ⟨pcLeft, pcRight⟩ := rejected badS
  obtain ⟨is, gs⟩ := pathS.keeps_wrapper imageS entryS
  obtain ⟨it, gt⟩ := pathT.keeps_wrapper imageT entryT
  have leftReads : ∀ slot ∈ frameSlots, (Access.read (beforeS.reg 2#5 + savedOffset 208 slot) .double).permitted beforeS.mem = true := by
    intro slot hit
    rw [spS]
    exact pathS.keeps_access _ (readsS slot hit)
  have rightReads : ∀ slot ∈ frameSlots, (Access.read (beforeT.reg 2#5 + savedOffset 208 slot) .double).permitted beforeT.mem = true := by
    intro slot hit
    rw [spT]
    exact pathT.keeps_access _ (readsT slot hit)
  obtain ⟨last, lastLen, finishS, finishT⟩ := finish_paired false beforeS beforeT
    (by simpa [finishOffset] using pcLeft) (by simpa [finishOffset] using pcRight)
    (spS.trans (sameStack.trans spT.symm)) is it gs gt leftReads rightReads
  have tailS : ExtendedReplay base polyChildren scalarChildren beforeS last (returned false beforeS) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly finishS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have tailT : ExtendedReplay base polyChildren scalarChildren beforeT last (returned false beforeT) := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly finishT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  exact ⟨front ++ last, returned false beforeS, returned false beforeT, (by simp only [List.length_append]; omega),
    pathS.append tailS, pathT.append tailT, (returned_effect false beforeS).1, (returned_effect false beforeT).1,
    (returned_effect false beforeS).2.1.trans (congrArg (· + 320#64) spS),
    (returned_effect false beforeT).2.1.trans (congrArg (· + 320#64) spT),
    restored_slots false beforeS spS, restored_slots false beforeT spT⟩

end Crypto.BlsG1Uncompress.RISCV64
