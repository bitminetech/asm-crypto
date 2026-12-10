import Proofs.BlsG1Uncompress.RISCVInfinityDispatch

set_option maxRecDepth 30000

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def tailBranch : Op := insn (.branch .ne 5 0 338) 4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tail_branch_checked : checkFragment 0x78 [tailBranch] = true := by decide +kernel

theorem tail_branch_data (s : CPU) : DataGrants [tailBranch] s := by
  apply DataGrants.no_memory
  decide +kernel

theorem tail_branch_linked {base : Addr} (s : CPU) (pc : s.pc = base + 0x78#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations [tailBranch] s) (execute [tailBranch] s) :=
  fragment_replay tail_branch_checked pc image entry (tail_branch_data s)

theorem tail_branch_effect (s : CPU) :
    (execute [tailBranch] s).pc = if s.reg 5#5 = 0#64 then s.pc + 4#64 else s.pc + 338#64 := by
  simp (config := {decide := true}) [execute, tailBranch, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  split <;> rfl

theorem tail_branch_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x78#64) (pcT : t.pc = base + 0x78#64)
    (equalTest : (s.reg 5#5 = 0#64) ↔ (t.reg 5#5 = 0#64))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute [tailBranch] s) ∧
      Replay base t events (execute [tailBranch] t) ∧
      (execute [tailBranch] s).pc = (execute [tailBranch] t).pc := by
  have trace : observations [tailBranch] s = observations [tailBranch] t := by
    simp [observations, tailBranch, insn, Op.accesses, scalar, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, pcS, pcT]
  refine ⟨observations [tailBranch] s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), tail_branch_linked s pcS imageS entryS, ?_, ?_⟩
  · rw [trace]; exact tail_branch_linked t pcT imageT entryT
  · rw [tail_branch_effect, tail_branch_effect, pcS, pcT]
    split <;> simp_all


def infinityAfterTail (s : CPU) : CPU := execute [tailBranch] (infinityScanned s)

theorem infinity_scan_branch_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (header : s.reg 19#5 = t.reg 19#5) (wire : s.reg 19#5 = 192#64)
    (input : s.reg 9#5 = t.reg 9#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : DataGrants tailScan (afterInfinityHeader s))
    (dataT : DataGrants tailScan (afterInfinityHeader t))
    (zeroS : tailValue (afterInfinityHeader s).mem ((afterInfinityHeader s).reg 9#5) = 0#64)
    (zeroT : tailValue (afterInfinityHeader t).mem ((afterInfinityHeader t).reg 9#5) = 0#64) :
    ∃ events, events.length ≤ 500 ∧ Replay base s events (infinityAfterTail s) ∧
      Replay base t events (infinityAfterTail t) ∧
      (infinityAfterTail s).pc = base + 0x7c#64 ∧ (infinityAfterTail t).pc = base + 0x7c#64 := by
  obtain ⟨front, frontLen, runS, runT⟩ := infinity_dispatch_scan_paired s t pcS pcT header wire input imageS imageT entryS entryT dataS dataT
  obtain ⟨is, es⟩ := runS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_code imageT entryT
  obtain ⟨_, _, _, _, posS, posT⟩ := infinity_dispatch_paired s t pcS pcT header wire imageS imageT entryS entryT
  have ps : (infinityScanned s).pc = base + 0x78#64 := by
    change (execute tailScan (afterInfinityHeader s)).pc = _
    rw [(scan_tail (afterInfinityHeader s)).pc, posS, BitVec.add_assoc]
    rfl
  have pt : (infinityScanned t).pc = base + 0x78#64 := by
    change (execute tailScan (afterInfinityHeader t)).pc = _
    rw [(scan_tail (afterInfinityHeader t)).pc, posT, BitVec.add_assoc]
    rfl
  have zs : (infinityScanned s).reg 5#5 = 0#64 := (scan_tail (afterInfinityHeader s)).value.trans zeroS
  have zt : (infinityScanned t).reg 5#5 = 0#64 := (scan_tail (afterInfinityHeader t)).value.trans zeroT
  obtain ⟨back, backLen, rs, rt, _⟩ := tail_branch_paired _ _ ps pt (by simp [zs, zt]) is it es et
  have endS : (infinityAfterTail s).pc = base + 0x7c#64 := by
    change (execute [tailBranch] (infinityScanned s)).pc = _
    rw [tail_branch_effect, if_pos zs, ps, BitVec.add_assoc]
    rfl
  have endT : (infinityAfterTail t).pc = base + 0x7c#64 := by
    change (execute [tailBranch] (infinityScanned t)).pc = _
    rw [tail_branch_effect, if_pos zt, pt, BitVec.add_assoc]
    rfl
  exact ⟨front ++ back, (by simp only [List.length_append]; omega), runS.append rs, runT.append rt, endS, endT⟩

end Crypto.BlsG1Uncompress.RISCV64
