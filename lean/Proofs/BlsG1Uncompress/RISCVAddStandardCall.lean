import Proofs.BlsG1Uncompress.RISCVAddStandardPlacement
import Proofs.BlsG1Uncompress.RISCVAddStandardResult

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpAdd.RISCV64.Standard
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)

theorem add_standard_public (base : Addr) (s t : CPU)
    (pcS : s.pc = base + 0x11a#64) (pcT : t.pc = base + 0x11a#64)
    (stack : s.reg 2#5 = t.reg 2#5) : EntryPublic (addStandardEntered base s) (addStandardEntered base t) := by
  have left := add_standard_entered base s pcS
  have right := add_standard_entered base t pcT
  exact ⟨left.1.trans right.1.symm,
    left.2.2.2.1.trans ((congrArg (fun x => x + 48#64) stack).trans right.2.2.2.1.symm),
    left.2.2.2.2.1.trans right.2.2.2.2.1.symm,
    left.2.2.2.2.2.1.trans ((congrArg (fun x => x + 144#64) stack).trans right.2.2.2.2.2.1.symm),
    left.2.1.trans right.2.1.symm, left.2.2.1.trans (stack.trans right.2.2.1.symm)⟩

theorem add_standard_paired {base : Addr} {s t : CPU}
    (hs : AddStandardPlacement base s) (ht : AddStandardPlacement base t)
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ events,
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions (addStandardTarget base)
        (addStandardEntered base s) events (runDecoded fullCode (addStandardEntered base s)) ∧
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions (addStandardTarget base)
        (addStandardEntered base t) events (runDecoded fullCode (addStandardEntered base t)) ∧
      (readLimbs (runDecoded fullCode (addStandardEntered base s)).mem ((addStandardEntered base s).reg 12#5)).value =
        Crypto.BlsFpAdd.ethlibReference (readLimbs s.mem (s.reg 2#5 + 48#64)).bytes
          (readLimbs s.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes ∧
      (readLimbs (runDecoded fullCode (addStandardEntered base t)).mem ((addStandardEntered base t).reg 12#5)).value =
        Crypto.BlsFpAdd.ethlibReference (readLimbs t.mem (t.reg 2#5 + 48#64)).bytes
          (readLimbs t.mem (base + BitVec.ofNat 64 riscvFourDelta)).bytes ∧
      (runDecoded fullCode (addStandardEntered base s)).reg 10#5 = 0#64 ∧
      (runDecoded fullCode (addStandardEntered base t)).reg 10#5 = 0#64 ∧
      (runDecoded fullCode (addStandardEntered base s)).pc = addStandardResume base &&& 18446744073709551614#64 ∧
      (runDecoded fullCode (addStandardEntered base t)).pc = addStandardResume base &&& 18446744073709551614#64 ∧
      (runDecoded fullCode (addStandardEntered base s)).reg 2#5 = s.reg 2#5 ∧
      (runDecoded fullCode (addStandardEntered base t)).reg 2#5 = t.reg 2#5 := by
  let left := add_standard_caller hs
  let right := add_standard_caller ht
  have flow := add_standard_public base s t hs.pc ht.pc stack
  obtain ⟨events, runS, runT, _, _, retS, retT, spS, spT, statusS, statusT⟩ := standard_add_paired left right flow
  have vS := standard_add_value left
  have vT := standard_add_value right
  have regsS := add_standard_entered base s hs.pc
  have regsT := add_standard_entered base t ht.pc
  simp only [regsS.2.2.2.2.2.2, regsS.2.2.2.1, regsS.2.2.2.2.1] at vS
  simp only [regsT.2.2.2.2.2.2, regsT.2.2.2.1, regsT.2.2.2.2.1] at vT
  exact ⟨events, runS, runT, vS, vT, statusS, statusT, by simpa only [regsS.2.1] using retS,
    by simpa only [regsT.2.1] using retT, spS.trans regsS.2.2.1, spT.trans regsT.2.2.1⟩

end Crypto.BlsG1Uncompress.RISCV64
