import Proofs.BlsG2Uncompress.RISCVTailBranch

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

def invalidTailReturned (s : CPU) : CPU := returned false (infinityAfterTail s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem invalid_tail_return_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (wire : s.reg 19#5 = 192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : DataGrants tailScan (afterInfinityHeader s))
    (dataT : DataGrants tailScan (afterInfinityHeader t))
    (badS : tailValue (afterInfinityHeader s).mem ((afterInfinityHeader s).reg 9#5) ≠ 0#64)
    (badT : tailValue (afterInfinityHeader t).mem ((afterInfinityHeader t).reg 9#5) ≠ 0#64)
    (readsS : ∀ slot ∈ frameSlots, (Access.read ((infinityAfterTail s).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityAfterTail s).mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read ((infinityAfterTail t).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityAfterTail t).mem = true) :
    ∃ events, events.length ≤ 600 ∧ Replay base s events (invalidTailReturned s) ∧ Replay base t events (invalidTailReturned t) ∧
      (invalidTailReturned s).reg 10#5 = 10#64 ∧ (invalidTailReturned t).reg 10#5 = 10#64 := by
  have header := same.regs 19#5 (by decide)
  have input := same.regs 9#5 (by decide)
  obtain ⟨a, aLen, frontS, frontT⟩ := infinity_dispatch_scan_paired s t pcS pcT header wire input imageS imageT entryS entryT dataS dataT
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  obtain ⟨_, _, _, _, dispatchS, dispatchT⟩ := infinity_dispatch_paired s t pcS pcT header wire imageS imageT entryS entryT
  have scanS : (infinityScanned s).pc = base + 0xa8#64 := by
    change (Crypto.BlsFp2Sgn0.RISCV64.execute tailScan (afterInfinityHeader s)).pc = _
    rw [(scan_tail (afterInfinityHeader s)).pc, dispatchS, BitVec.add_assoc]; rfl
  have scanT : (infinityScanned t).pc = base + 0xa8#64 := by
    change (Crypto.BlsFp2Sgn0.RISCV64.execute tailScan (afterInfinityHeader t)).pc = _
    rw [(scan_tail (afterInfinityHeader t)).pc, dispatchT, BitVec.add_assoc]; rfl
  have nzS : (infinityScanned s).reg 5#5 ≠ 0#64 := fun h => badS ((scan_tail (afterInfinityHeader s)).value.symm.trans h)
  have nzT : (infinityScanned t).reg 5#5 ≠ 0#64 := fun h => badT ((scan_tail (afterInfinityHeader t)).value.symm.trans h)
  obtain ⟨b, bLen, branchS, branchT, _⟩ := tail_branch_paired _ _ scanS scanT (by simp [nzS, nzT]) is it es et
  obtain ⟨js, fs⟩ := branchS.keeps_code is es
  obtain ⟨jt, ft⟩ := branchT.keeps_code it et
  have posS : (infinityAfterTail s).pc = base + 0x20e#64 := by
    change (Crypto.BlsFp2Sgn0.RISCV64.execute [tailBranch] (infinityScanned s)).pc = _
    rw [tail_branch_effect, if_neg nzS, scanS, BitVec.add_assoc]; rfl
  have posT : (infinityAfterTail t).pc = base + 0x20e#64 := by
    change (Crypto.BlsFp2Sgn0.RISCV64.execute [tailBranch] (infinityScanned t)).pc = _
    rw [tail_branch_effect, if_neg nzT, scanT, BitVec.add_assoc]; rfl
  have stack : (infinityAfterTail s).reg 2#5 = (infinityAfterTail t).reg 2#5 :=
    (infinity_after_tail_registers s).1.trans ((same.regs 2#5 (by decide)).trans (infinity_after_tail_registers t).1.symm)
  obtain ⟨c, cLen, leaveS, leaveT⟩ := finish_paired false _ _ posS posT stack js jt fs ft readsS readsT
  exact ⟨(a ++ b) ++ c, (by simp only [List.length_append]; omega), (frontS.append branchS).append leaveS, (frontT.append branchT).append leaveT,
    (returned_effect false _).1, (returned_effect false _).1⟩

#print axioms invalid_tail_return_paired

end Crypto.BlsG2Uncompress.RISCV64
