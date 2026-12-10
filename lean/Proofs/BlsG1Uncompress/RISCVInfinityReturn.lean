import Proofs.BlsG1Uncompress.RISCVReturnReplay
import Proofs.BlsG1Uncompress.RISCVInfinityJump

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def infinityJumped (s : CPU) : CPU := execute [infinityJump] (infinityZState s)

def infinityReturned (s : CPU) : CPU := returned true (infinityJumped s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_stores_return_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x7c#64) (pcT : t.pc = base + 0x7c#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (xS : OnePermissions .infinityX base s) (xT : OnePermissions .infinityX base t)
    (yS : OnePermissions .infinityY base (infinityXState s))
    (yT : OnePermissions .infinityY base (infinityXState t))
    (zS : ∀ n < 6, (Access.write ((infinityYState s).reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted (infinityYState s).mem = true)
    (zT : ∀ n < 6, (Access.write ((infinityYState t).reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted (infinityYState t).mem = true)
    (readsS : ∀ slot ∈ frameSlots, (Access.read ((infinityJumped s).reg 2#5 + savedOffset 208 slot) .double).permitted (infinityJumped s).mem = true)
    (readsT : ∀ slot ∈ frameSlots, (Access.read ((infinityJumped t).reg 2#5 + savedOffset 208 slot) .double).permitted (infinityJumped t).mem = true) :
    ∃ events, events.length ≤ 500 ∧ Replay base s events (infinityReturned s) ∧ Replay base t events (infinityReturned t) ∧
      (infinityReturned s).reg 10#5 = 0#64 ∧ (infinityReturned t).reg 10#5 = 0#64 := by
  obtain ⟨a, aLen, asRun, atRun⟩ := infinity_stores_paired s t pcS pcT imageS imageT entryS entryT same xS xT yS yT zS zT
  obtain ⟨is, es⟩ := asRun.keeps_code imageS entryS
  obtain ⟨it, et⟩ := atRun.keeps_code imageT entryT
  have xs := one_store_exit .infinityX base s pcS xS.sourceValid xS.destValid xS.separate
  have xt := one_store_exit .infinityX base t pcT xT.sourceValid xT.destValid xT.separate
  have ys := one_store_exit .infinityY base (infinityXState s) xs.1 yS.sourceValid yS.destValid yS.separate
  have yt := one_store_exit .infinityY base (infinityXState t) xt.1 yT.sourceValid yT.destValid yT.separate
  have zs := zero_store_exit base (infinityYState s) ys.1
  have zt := zero_store_exit base (infinityYState t) yt.1
  obtain ⟨b, bLen, bs, bt, ps, pt⟩ := infinity_jump_paired _ _ zs.1 zt.1 is it es et
  obtain ⟨js, fs⟩ := bs.keeps_code is es
  obtain ⟨jt, ft⟩ := bt.keeps_code it et
  have stackS : (infinityZState s).reg 2#5 = s.reg 2#5 := zs.2.trans (ys.2.1.trans xs.2.1)
  have stackT : (infinityZState t).reg 2#5 = t.reg 2#5 := zt.2.trans (yt.2.1.trans xt.2.1)
  have jumpStack (u : CPU) : (execute [infinityJump] u).reg 2#5 = u.reg 2#5 := by
    rw [infinity_jump_effect]
    rfl
  have stack : (infinityJumped s).reg 2#5 = (infinityJumped t).reg 2#5 :=
    (jumpStack (infinityZState s)).trans (stackS.trans
      ((same.regs 2#5 (by decide)).trans (stackT.symm.trans (jumpStack (infinityZState t)).symm)))
  obtain ⟨c, cLen, cs, ct⟩ := finish_paired true _ _ ps pt stack js jt fs ft readsS readsT
  exact ⟨(a ++ b) ++ c, (by simp only [List.length_append]; omega), (asRun.append bs).append cs, (atRun.append bt).append ct,
    (returned_effect true _).1, (returned_effect true _).1⟩

end Crypto.BlsG1Uncompress.RISCV64
