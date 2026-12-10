import Proofs.BlsG1Uncompress.RISCVZeroReplay

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

structure OnePermissions (site : OneSite) (base : Addr) (s : CPU) : Prop where
  sourceValid : (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6).Valid
  destValid : (copiedRegion (site.destination s) 6).Valid
  separate : (copiedRegion (site.destination s) 6).Disjoint
    (copiedRegion (base + BitVec.ofNat 64 riscvOneDelta) 6)
  readable : ∀ n < 6, (Access.read
    (base + BitVec.ofNat 64 riscvOneDelta + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true
  writable : ∀ n < 6, (Access.write
    (site.destination s + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true

def storeOneState (site : OneSite) (s : CPU) : CPU := runCopy (execute site.setup s) 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem paired_one {base : Addr} (site : OneSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (permsS : OnePermissions site base s) (permsT : OnePermissions site base t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (storeOneState site s) ∧
      Replay base t events (storeOneState site t) ∧
      PublicFlow [0#5, 2#5, 18#5] (storeOneState site s) (storeOneState site t) := by
  obtain ⟨events, eventsLen, runS, runT⟩ := one_store_paired_with_words site s t pcS pcT imageS imageT entryS entryT same
    permsS.sourceValid permsS.destValid permsT.destValid permsS.separate permsT.separate
    permsS.readable permsT.readable permsS.writable permsT.writable
  have a := one_store_exit site base s pcS permsS.sourceValid permsS.destValid permsS.separate
  have b := one_store_exit site base t pcT permsT.sourceValid permsT.destValid permsT.separate
  refine ⟨events, eventsLen, runS, runT, a.1.trans b.1.symm, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · change (runCopy (execute site.setup s) 6).reg 2#5 = (runCopy (execute site.setup t) 6).reg 2#5
    rw [a.2.1, b.2.1]; exact same.regs _ (by decide)
  · change (runCopy (execute site.setup s) 6).reg 18#5 = (runCopy (execute site.setup t) 6).reg 18#5
    rw [a.2.2, b.2.2]; exact same.regs _ (by decide)

def infinityXState (s : CPU) : CPU := storeOneState .infinityX s
def infinityYState (s : CPU) : CPU := storeOneState .infinityY (infinityXState s)
def infinityZState (s : CPU) : CPU := zeroLoop (execute zeroSetup (infinityYState s)) 6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_stores_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x7c#64) (pcT : t.pc = base + 0x7c#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (xS : OnePermissions .infinityX base s) (xT : OnePermissions .infinityX base t)
    (yS : OnePermissions .infinityY base (infinityXState s))
    (yT : OnePermissions .infinityY base (infinityXState t))
    (zS : ∀ n < 6, (Access.write ((infinityYState s).reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted (infinityYState s).mem = true)
    (zT : ∀ n < 6, (Access.write ((infinityYState t).reg 18#5 + 96#64 + BitVec.ofNat 64 (8 * n)) .double).permitted (infinityYState t).mem = true) :
    ∃ events, events.length ≤ 300 ∧ Replay base s events (infinityZState s) ∧ Replay base t events (infinityZState t) := by
  obtain ⟨a, aLen, asRun, atRun, flow⟩ := paired_one .infinityX s t pcS pcT imageS imageT entryS entryT same xS xT
  obtain ⟨is, es⟩ := asRun.keeps_code imageS entryS
  obtain ⟨it, et⟩ := atRun.keeps_code imageT entryT
  have ps : (infinityXState s).pc = base + 0x9e#64 := by
    exact (one_store_exit .infinityX base s pcS xS.sourceValid xS.destValid xS.separate).1
  have pt : (infinityXState t).pc = base + 0x9e#64 := by
    exact (one_store_exit .infinityX base t pcT xT.sourceValid xT.destValid xT.separate).1
  obtain ⟨b, bLen, bs, bt, flowB⟩ := paired_one .infinityY _ _ ps pt is it es et flow yS yT
  obtain ⟨js, fs⟩ := bs.keeps_code is es
  obtain ⟨jt, ft⟩ := bt.keeps_code it et
  have qs : (infinityYState s).pc = base + 0xc2#64 := by
    exact (one_store_exit .infinityY base _ ps yS.sourceValid yS.destValid yS.separate).1
  have qt : (infinityYState t).pc = base + 0xc2#64 := by
    exact (one_store_exit .infinityY base _ pt yT.sourceValid yT.destValid yT.separate).1
  have zeroFlow : PublicFlow [0#5, 18#5] (infinityYState s) (infinityYState t) := by
    refine ⟨flowB.pc, ?_⟩
    intro r member
    apply flowB.regs r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide
  obtain ⟨c, cLen, cs, ct⟩ := zero_store_paired _ _ qs qt js jt fs ft zeroFlow zS zT
  exact ⟨(a ++ b) ++ c, (by simp only [List.length_append]; omega), (asRun.append bs).append cs, (atRun.append bt).append ct⟩

end Crypto.BlsG1Uncompress.RISCV64
