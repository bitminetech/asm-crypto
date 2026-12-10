import Proofs.BlsG1Uncompress.RISCVParserRejectDispatch
import Proofs.BlsG1Uncompress.RISCVReturnReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

theorem finite_parser_reject_return_paired {base : Addr} {s t : CPU} {events : List (List Access)}
    {children : List (List (Array UInt8) × Addr)}
    (member : (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ children)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t)
    (ps : FiniteParserPlacement base s) (pt : FiniteParserPlacement base t)
    (rs : Replay base s events (finiteParserEntered base s))
    (rt : Replay base t events (finiteParserEntered base t))
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (badS : ¬(parserChild (finite_parser_caller accessS ps rs)).valid)
    (badT : ¬(parserChild (finite_parser_caller accessT pt rt)).valid)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 208 slot) .double).permitted s.mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read (t.reg 2#5 + savedOffset 208 slot) .double).permitted t.mem = true) :
    ∃ seen left right,
      seen.length ≤ events.length + 5200 ∧ LinkedReplay base children s seen left ∧ LinkedReplay base children t seen right ∧
      left.reg 10#5 = 10#64 ∧ right.reg 10#5 = 10#64 ∧
      left.reg 2#5 = s.reg 2#5 + 320#64 ∧ right.reg 2#5 = t.reg 2#5 + 320#64 ∧
      RestoredSlots (s.reg 2#5) left ∧ RestoredSlots (t.reg 2#5) right := by
  obtain ⟨front, beforeS, beforeT, frontLen, runS, runT, pcS, pcT, stackS, stackT⟩ :=
    finite_parser_reject_dispatch_paired member accessS accessT ps pt rs rt rfl sameStack badS badT imageS imageT entryS entryT
  obtain ⟨is, gs⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, gt⟩ := runT.keeps_wrapper imageT entryT
  have leftReads : ∀ slot ∈ frameSlots, (Access.read (beforeS.reg 2#5 + savedOffset 208 slot) .double).permitted beforeS.mem = true := by
    intro slot hit
    rw [stackS]
    exact runS.keeps_access _ (readsS slot hit)
  have rightReads : ∀ slot ∈ frameSlots, (Access.read (beforeT.reg 2#5 + savedOffset 208 slot) .double).permitted beforeT.mem = true := by
    intro slot hit
    rw [stackT]
    exact runT.keeps_access _ (readsT slot hit)
  have same : beforeS.reg 2#5 = beforeT.reg 2#5 := stackS.trans (sameStack.trans stackT.symm)
  obtain ⟨last, lastLen, finishS, finishT⟩ := finish_paired false beforeS beforeT
    (by simpa [finishOffset] using pcS) (by simpa [finishOffset] using pcT) same is it gs gt leftReads rightReads
  exact ⟨front ++ last, returned false beforeS, returned false beforeT, (by simp only [List.length_append]; omega),
    runS.append finishS.linked, runT.append finishT.linked,
    (returned_effect false beforeS).1, (returned_effect false beforeT).1,
    (returned_effect false beforeS).2.1.trans (congrArg (· + 320#64) stackS),
    (returned_effect false beforeT).2.1.trans (congrArg (· + 320#64) stackT),
    restored_slots false beforeS stackS, restored_slots false beforeT stackT⟩

end Crypto.BlsG1Uncompress.RISCV64
