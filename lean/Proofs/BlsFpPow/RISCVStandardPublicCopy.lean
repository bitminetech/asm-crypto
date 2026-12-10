import Proofs.BlsFpPow.RISCVStandardAccumulatorSeed
import Proofs.BlsFpPow.RISCVStandardPublicBasics

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU)

theorem copy_setup_public (args : List Op) (linear : ∀ op ∈ args, FetchLinear op)
    {s t : CPU} {pc srcS srcT dstS dstT : Addr} (start : s.pc = t.pc)
    (a : CopyAddresses (execute args s) pc srcS dstS)
    (b : CopyAddresses (execute args t) pc srcT dstT)
    (src : srcS = srcT) (dst : dstS = dstT) :
    copySetupEvents args s = copySetupEvents args t := by
  have before := (fetch_linear_public args start linear).1
  have copy := repeated_copy_public 6 (a.position.trans b.position.symm)
    (a.input.trans (src.trans b.input.symm)) (a.output.trans (dst.trans b.output.symm))
  simp only [copySetupEvents, before, copy]

theorem zero_accumulator_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU}
    (frameS : CallerFrame a s) (frameT : CallerFrame b t)
    (pcS : s.pc = base + 190#64) (pcT : t.pc = base + 190#64)
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ outS outT events, events.length = 42 ∧ Serial base s events outS ∧ Serial base t events outT ∧
      CallerFrame a outS ∧ CallerFrame b outT ∧ outS.pc = base + 396#64 ∧ outT.pc = base + 396#64 ∧
      (slotWords a.cpu outS 0).value = montgomeryOne ∧ (slotWords b.cpu outT 0).value = montgomeryOne := by
  obtain ⟨runS, frameS', finalS, valueS, addrS, lastS⟩ := zero_accumulator_exact a frameS pcS imagesS
  obtain ⟨runT, frameT', finalT, valueT, addrT, lastT⟩ := zero_accumulator_exact b frameT pcT imagesT
  have preparation := copy_setup_public OneSite.zero.prepare OneSite.zero.prepare_fetch
    (pcS.trans pcT.symm) addrS addrT rfl (pub.slot 0)
  have tail := lastS.trans lastT.symm
  have same : zeroEvents s = zeroEvents t := by
    simp only [zeroEvents, preparation, skip_fetch.access, tail]
  exact ⟨_, _, zeroEvents s, rfl, runS, same.symm ▸ runT, frameS', frameT', finalS, finalT, valueS, valueT⟩

theorem lead_accumulator_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b) {s t : CPU} (i : Fin 16)
    (frameS : CallerFrame a s) (frameT : CallerFrame b t)
    (digitS : s.reg 21#5 = BitVec.ofNat 64 i.val) (digitT : t.reg 21#5 = BitVec.ofNat 64 i.val)
    (pcS : s.pc = base + 226#64) (pcT : t.pc = base + 226#64)
    (imagesS : Images base s) (imagesT : Images base t)
    (tableS : ∀ j : Fin 16, (slotWords a.cpu s (digitSlot j)).value = tableValue a j.val)
    (tableT : ∀ j : Fin 16, (slotWords b.cpu t (digitSlot j)).value = tableValue b j.val) :
    ∃ outS outT events, events.length = 43 ∧ Serial base s events outS ∧ Serial base t events outT ∧
      Accumulator a outS i.val ∧ Accumulator b outT i.val ∧ outS.pc = base + 266#64 ∧ outT.pc = base + 266#64 ∧
      outS.reg 19#5 = s.reg 19#5 ∧ outT.reg 19#5 = t.reg 19#5 := by
  obtain ⟨pathS, afterS, finalS, keptS, addrS⟩ := lead_accumulator_exact a i frameS digitS pcS imagesS tableS
  obtain ⟨pathT, afterT, finalT, keptT, addrT⟩ := lead_accumulator_exact b i frameT digitT pcT imagesT tableT
  have same := copy_setup_public leadingArgs leading_linear (pcS.trans pcT.symm) addrS addrT (pub.slot (digitSlot i)) (pub.slot 0)
  exact ⟨_, _, copySetupEvents leadingArgs s, rfl, pathS, same.symm ▸ pathT, afterS, afterT, finalS, finalT, keptS, keptT⟩

end Crypto.BlsFpPow.RISCV64.Standard
