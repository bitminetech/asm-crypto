import Proofs.BlsG2Uncompress.RISCVInfinityReturn

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)

structure InfinityReturnPermissions (base : Addr) (s : CPU) : Prop where
  stores : StorePermissions base s
  reads : ∀ slot ∈ frameSlots, (Access.read ((infinityJumped s).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityJumped s).mem = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_scan_return_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x24#64) (pcT : t.pc = base + 0x24#64)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (wire : s.reg 19#5 = 192#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : DataGrants tailScan (afterInfinityHeader s))
    (dataT : DataGrants tailScan (afterInfinityHeader t))
    (zeroS : tailValue (afterInfinityHeader s).mem ((afterInfinityHeader s).reg 9#5) = 0#64)
    (zeroT : tailValue (afterInfinityHeader t).mem ((afterInfinityHeader t).reg 9#5) = 0#64)
    (permsS : InfinityReturnPermissions base (infinityAfterTail s))
    (permsT : InfinityReturnPermissions base (infinityAfterTail t)) :
    ∃ events, events.length ≤ 1100 ∧ Replay base s events (infinityReturned (infinityAfterTail s)) ∧
      Replay base t events (infinityReturned (infinityAfterTail t)) ∧
      (infinityReturned (infinityAfterTail s)).reg 10#5 = 0#64 ∧
      (infinityReturned (infinityAfterTail t)).reg 10#5 = 0#64 := by
  obtain ⟨a, aLen, frontS, frontT, posS, posT⟩ := infinity_scan_branch_paired s t pcS pcT
    (same.regs 19#5 (by decide)) wire (same.regs 9#5 (by decide)) imageS imageT entryS entryT
    dataS dataT zeroS zeroT
  obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
  have aRegs := infinity_after_tail_registers s
  have bRegs := infinity_after_tail_registers t
  have flow : PublicFlow [0#5, 2#5, 18#5] (infinityAfterTail s) (infinityAfterTail t) := by
    refine ⟨posS.trans posT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact aRegs.1.trans ((same.regs 2#5 (by decide)).trans bRegs.1.symm)
    · exact aRegs.2.trans ((same.regs 18#5 (by decide)).trans bRegs.2.symm)
  obtain ⟨b, bLen, backS, backT, statusS, statusT⟩ := infinity_stores_return_paired _ _ posS posT is it es et flow
    permsS.stores permsT.stores permsS.reads permsT.reads
  exact ⟨a ++ b, (by simp only [List.length_append]; omega), frontS.append backS, frontT.append backT, statusS, statusT⟩

#print axioms infinity_scan_return_paired

end Crypto.BlsG2Uncompress.RISCV64
