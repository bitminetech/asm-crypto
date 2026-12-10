import Proofs.BlsG1Uncompress.RISCVNegStandardGrants
import Proofs.BlsG1Uncompress.RISCVNegStandardResult

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (EntryPublic genericCode)
open Crypto.AES128CTR.RISCV64 (runDecoded)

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
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions (negStandardTarget base)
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
  obtain ⟨events, runS, runT, _, _, retS, retT, spS, spT, statusS, statusT, _, _⟩ :=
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
  exact ⟨events, runS, runT, vS, vT, statusS, statusT, by simpa only [regsS.2.1] using retS,
    by simpa only [regsT.2.1] using retT, spS.trans regsS.2.2.1, spT.trans regsT.2.2.1⟩

end Crypto.BlsG1Uncompress.RISCV64
