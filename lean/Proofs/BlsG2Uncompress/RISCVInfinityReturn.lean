import Proofs.BlsG2Uncompress.RISCVInfinityStores
import Proofs.BlsG2Uncompress.RISCVReturnReplay
import Proofs.BlsG2Uncompress.RISCVInfinityJump

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def infinityJumped (s : CPU) : CPU := execute [infinityJump] (infinityStored s)

def infinityReturned (s : CPU) : CPU := returned true (infinityJumped s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_stores_return_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xac#64) (pcT : t.pc = base + 0xac#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (ps : StorePermissions base s) (pt : StorePermissions base t)
    (readsS : ∀ slot ∈ frameSlots, (Access.read ((infinityJumped s).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityJumped s).mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read ((infinityJumped t).reg 2#5 + savedOffset 400 slot) .double).permitted (infinityJumped t).mem = true) :
    ∃ events, events.length ≤ 600 ∧ Replay base s events (infinityReturned s) ∧ Replay base t events (infinityReturned t) ∧
      (infinityReturned s).reg 10#5 = 0#64 ∧ (infinityReturned t).reg 10#5 = 0#64 := by
  obtain ⟨a, aLen, asRun, atRun⟩ := infinity_stores_paired s t pcS pcT imageS imageT entryS entryT same ps pt
  obtain ⟨is, es⟩ := asRun.keeps_code imageS entryS
  obtain ⟨it, et⟩ := atRun.keeps_code imageT entryT
  have zs := store_effect s pcS ps
  have zt := store_effect t pcT pt
  obtain ⟨b, bLen, bs, bt, ps, pt⟩ := infinity_jump_paired _ _ zs.pc zt.pc is it es et
  obtain ⟨js, fs⟩ := bs.keeps_code is es
  obtain ⟨jt, ft⟩ := bt.keeps_code it et
  have stackS := zs.stack
  have stackT := zt.stack
  have jumpStack (u : CPU) : (execute [infinityJump] u).reg 2#5 = u.reg 2#5 := by
    rw [infinity_jump_effect]
    rfl
  have stack : (infinityJumped s).reg 2#5 = (infinityJumped t).reg 2#5 :=
    (jumpStack (infinityStored s)).trans (stackS.trans
      ((same.regs 2#5 (by decide)).trans (stackT.symm.trans (jumpStack (infinityStored t)).symm)))
  obtain ⟨c, cLen, cs, ct⟩ := finish_paired true _ _ ps pt stack js jt fs ft readsS readsT
  exact ⟨(a ++ b) ++ c, (by simp only [List.length_append]; omega), (asRun.append bs).append cs, (atRun.append bt).append ct,
    (returned_effect true _).1, (returned_effect true _).1⟩

#print axioms infinity_stores_return_paired

end Crypto.BlsG2Uncompress.RISCV64
