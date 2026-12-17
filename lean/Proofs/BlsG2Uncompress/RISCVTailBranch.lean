import Proofs.BlsG2Uncompress.RISCVReturnReplay
import Proofs.BlsG2Uncompress.RISCVInfinityDispatch

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem tail_branch_linked {base : Addr} (s : CPU) (pc : s.pc = base + 0xa8#64)
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s (observations [tailBranch] s) (execute [tailBranch] s) :=
  fragment_replay tail_branch_checked pc image entry (tail_branch_data s)

theorem tail_branch_effect (s : CPU) :
    (execute [tailBranch] s).pc = if s.reg 5#5 = 0#64 then s.pc + 4#64 else s.pc + 358#64 := by
  simp (config := {decide := true}) [execute, tailBranch, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken]
  rw [show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  split <;> rfl

theorem tail_branch_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xa8#64) (pcT : t.pc = base + 0xa8#64)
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
      (infinityAfterTail s).pc = base + 0xac#64 ∧ (infinityAfterTail t).pc = base + 0xac#64 := by
  obtain ⟨front, frontLen, runS, runT⟩ := infinity_dispatch_scan_paired s t pcS pcT header wire input imageS imageT entryS entryT dataS dataT
  obtain ⟨is, es⟩ := runS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := runT.keeps_code imageT entryT
  obtain ⟨_, _, _, _, posS, posT⟩ := infinity_dispatch_paired s t pcS pcT header wire imageS imageT entryS entryT
  have ps : (infinityScanned s).pc = base + 0xa8#64 := by
    change (execute tailScan (afterInfinityHeader s)).pc = _
    rw [(scan_tail (afterInfinityHeader s)).pc, posS, BitVec.add_assoc]
    rfl
  have pt : (infinityScanned t).pc = base + 0xa8#64 := by
    change (execute tailScan (afterInfinityHeader t)).pc = _
    rw [(scan_tail (afterInfinityHeader t)).pc, posT, BitVec.add_assoc]
    rfl
  have zs : (infinityScanned s).reg 5#5 = 0#64 := (scan_tail (afterInfinityHeader s)).value.trans zeroS
  have zt : (infinityScanned t).reg 5#5 = 0#64 := (scan_tail (afterInfinityHeader t)).value.trans zeroT
  obtain ⟨back, backLen, rs, rt, _⟩ := tail_branch_paired _ _ ps pt (by simp [zs, zt]) is it es et
  have endS : (infinityAfterTail s).pc = base + 0xac#64 := by
    change (execute [tailBranch] (infinityScanned s)).pc = _
    rw [tail_branch_effect, if_pos zs, ps, BitVec.add_assoc]
    rfl
  have endT : (infinityAfterTail t).pc = base + 0xac#64 := by
    change (execute [tailBranch] (infinityScanned t)).pc = _
    rw [tail_branch_effect, if_pos zt, pt, BitVec.add_assoc]
    rfl
  exact ⟨front ++ back, (by simp only [List.length_append]; omega), runS.append rs, runT.append rt, endS, endT⟩

theorem infinity_after_tail_registers (s : CPU) :
    (infinityAfterTail s).reg 2#5 = s.reg 2#5 ∧ (infinityAfterTail s).reg 18#5 = s.reg 18#5 := by
  have test1 := route_header .compressed s
  have test2 := route_header .infinity (afterCompressed s)
  have test3 := route_header .infinityHeader (afterInfinity s)
  have scan := scan_tail (afterInfinityHeader s)
  have jumpStack : (infinityAfterTail s).reg 2#5 = (infinityScanned s).reg 2#5 := by
    change (Crypto.AES128CTR.RISCV64.runDecoded [tailBranch] (infinityScanned s)).reg 2#5 = _
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  have jumpOutput : (infinityAfterTail s).reg 18#5 = (infinityScanned s).reg 18#5 := by
    change (Crypto.AES128CTR.RISCV64.runDecoded [tailBranch] (infinityScanned s)).reg 18#5 = _
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  exact ⟨jumpStack.trans (scan.stack.trans (test3.stack.trans (test2.stack.trans test1.stack))),
    jumpOutput.trans (scan.output.trans (test3.output.trans (test2.output.trans test1.output)))⟩


theorem dispatch_input (s : CPU) :
    (afterInfinityHeader (entryLoaded s)).reg 9#5 = s.reg 10#5 ∧
      (afterInfinityHeader (entryLoaded s)).mem = (execute capture s).mem := by
  have a := route_header .compressed (entryLoaded s)
  have b := route_header .infinity (afterCompressed (entryLoaded s))
  have c := route_header .infinityHeader (afterInfinity (entryLoaded s))
  exact ⟨c.input.trans (b.input.trans (a.input.trans (entry_facts s).input)),
    c.memory.trans (b.memory.trans (a.memory.trans (entry_facts s).memory))⟩

theorem dispatch_zero_of_input (s : CPU) (valid : (captureSavedRegion s).Valid)
    (outside : ∀ i < 96, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i))
    (zero : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5))) 1 = true) :
    tailValue (afterInfinityHeader (entryLoaded s)).mem
      ((afterInfinityHeader (entryLoaded s)).reg 9#5) = 0#64 := by
  apply (scanned_infinity_bytes _ _).mpr
  rw [(dispatch_input s).1, (dispatch_input s).2]
  have same : Crypto.BlsG2Uncompress.ARM64.readMemoryBytes (execute capture s).mem (s.reg 10#5) =
      Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 10#5) := by
    apply Vector.ext
    intro i fits
    simp only [Crypto.BlsG2Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn]
    rw [capture_read_outside s _ valid (outside i fits)]
  rw [same]
  exact zero


#print axioms tail_branch_linked
#print axioms tail_branch_effect
#print axioms tail_branch_paired
#print axioms infinity_scan_branch_paired
#print axioms infinity_after_tail_registers
#print axioms dispatch_input
#print axioms dispatch_zero_of_input

end Crypto.BlsG2Uncompress.RISCV64
