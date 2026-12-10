import Proofs.BlsG1Uncompress.RISCVExtendedFrame
import Proofs.BlsG1Uncompress.RISCVSignReplay
import Proofs.BlsG1Uncompress.RISCVSignStandardSetup

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem sign_dispatch_after {base : Addr} {s t readyS readyT : CPU} {seen : List (List Access)}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = signStandardResume base) (pcT : readyT.pc = signStandardResume base)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5) (header : readyS.reg 19#5 = readyT.reg 19#5)
    (sign : readyS.mem.read64 (readyS.reg 2#5 + 192#64) = readyT.mem.read64 (readyT.reg 2#5 + 192#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (readsS : (Access.read (s.reg 2#5 + 192#64) .double).permitted s.mem = true)
    (readsT : (Access.read (t.reg 2#5 + 192#64) .double).permitted t.mem = true) :
    ∃ events left right,
      events.length ≤ seen.length + 100 ∧ ExtendedReplay base polyChildren scalarChildren s events left ∧
      ExtendedReplay base polyChildren scalarChildren t events right ∧
      (readyS.mem.read64 (readyS.reg 2#5 + 192#64) = ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64) →
        left.pc = base + 0x16e#64 ∧ right.pc = base + 0x16e#64) ∧
      (readyS.mem.read64 (readyS.reg 2#5 + 192#64) ≠ ((readyS.reg 19#5 >>> (5 : Nat)) &&& 1#64) →
        left.pc = base + 0x14a#64 ∧ right.pc = base + 0x14a#64) ∧
      left.reg 2#5 = s.reg 2#5 ∧ right.reg 2#5 = t.reg 2#5 ∧
      left.mem = readyS.mem ∧ right.mem = readyT.mem ∧
      left.reg 18#5 = readyS.reg 18#5 ∧ right.reg 18#5 = readyT.reg 18#5 := by
  obtain ⟨is, es⟩ := runS.keeps_wrapper imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_wrapper imageT entryT
  have stack : readyS.reg 2#5 = readyT.reg 2#5 := stackS.trans (sameStack.trans stackT.symm)
  have flow : PublicFlow [0#5, 2#5, 19#5] readyS readyT := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact stack
    · exact header
  have readableS : (Access.read (readyS.reg 2#5 + 192#64) .double).permitted readyS.mem = true := by
    rw [stackS]; exact runS.keeps_access _ readsS
  have readableT : (Access.read (readyT.reg 2#5 + 192#64) .double).permitted readyT.mem = true := by
    rw [stackT]; exact runT.keeps_access _ readsT
  obtain ⟨a, aLen, branchS, branchT⟩ := sign_paired readyS readyT
    (by simpa [signStandardResume] using pcS) (by simpa [signStandardResume] using pcT) flow is it es et readableS readableT
  let left := execute signDecision readyS
  let right := execute signDecision readyT
  have equalPC : left.pc = right.pc := sign_destination_agrees readyS readyT (pcS.trans pcT.symm) header sign
  have tailS : ExtendedReplay base polyChildren scalarChildren readyS a left := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly branchS.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  have tailT : ExtendedReplay base polyChildren scalarChildren readyT a right := by
    simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.poly branchT.linked (StandardMixedReplay.nil _)) (ExtendedReplay.nil _)
  refine ⟨seen ++ a, left, right, (by simp only [List.length_append]; omega), runS.append tailS, runT.append tailT, ?_, ?_,
    (route_sign readyS).stack.trans stackS, (route_sign readyT).stack.trans stackT,
    (route_sign readyS).memory, (route_sign readyT).memory, (route_sign readyS).output, (route_sign readyT).output⟩
  · intro same
    have dest : left.pc = base + 0x16e#64 := by
      rw [(route_sign readyS).pc, if_pos same, pcS]
      simp [signStandardResume, BitVec.add_assoc]
    exact ⟨dest, equalPC.symm.trans dest⟩
  · intro different
    have dest : left.pc = base + 0x14a#64 := by
      rw [(route_sign readyS).pc, if_neg different, pcS]
      simp [signStandardResume, BitVec.add_assoc]
    exact ⟨dest, equalPC.symm.trans dest⟩

end Crypto.BlsG1Uncompress.RISCV64
