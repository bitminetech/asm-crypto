import Proofs.BlsG2Uncompress.PointMemory
import Proofs.BlsG2Uncompress.RISCVZeroReplay

namespace Crypto.BlsG2Uncompress.RISCV64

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

open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zeroCycle)

def storeZeroState (site : ZeroSite) (s : CPU) := zeroLoop (execute (zeroSetup site) s) site.words

def ZeroPermissions (site : ZeroSite) (s : CPU) : Prop := ∀ n < site.words,
  (Access.write (site.dest (s.reg 18#5) (s.reg 2#5) + BitVec.ofNat 64 (8 * n)) .double).permitted s.mem = true

theorem zero_keeps_output (site : ZeroSite) (s : CPU) :
    (storeZeroState site s).reg 18#5 = s.reg 18#5 := by
  have cycle (u : CPU) : (zeroLoop u site.words).reg 18#5 = u.reg 18#5 := by
    have loop (n : Nat) : (zeroLoop u n).reg 18#5 = u.reg 18#5 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have keep : (Crypto.AES128CTR.RISCV64.runDecoded zeroCycle (zeroLoop u n)).reg 18#5 =
            (zeroLoop u n).reg 18#5 := by
          apply Crypto.AES128CTR.RISCV64.run_keeps_register
          decide +kernel
        exact keep.trans ih
    exact loop site.words
  apply (cycle _).trans
  change (Crypto.AES128CTR.RISCV64.runDecoded (zeroSetup site) s).reg 18#5 = _
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  cases site <;> decide +kernel

theorem paired_zero {base : Addr} (site : ZeroSite) (s t : CPU)
    (pcS : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) (pcT : t.pc = base + BitVec.ofNat 64 (zeroOffset site))
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (permsS : ZeroPermissions site s) (permsT : ZeroPermissions site t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (storeZeroState site s) ∧
      Replay base t events (storeZeroState site t) ∧
      PublicFlow [0#5, 2#5, 18#5] (storeZeroState site s) (storeZeroState site t) := by
  obtain ⟨events, count, left, right⟩ :=
    zero_store_paired site s t pcS pcT imageS imageT entryS entryT same permsS permsT
  have a := zero_store_exit site base s pcS
  have b := zero_store_exit site base t pcT
  refine ⟨events, count, left, right, a.1.trans b.1.symm, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact a.2.trans ((same.regs _ (by decide)).trans b.2.symm)
  · exact (zero_keeps_output site s).trans ((same.regs _ (by decide)).trans (zero_keeps_output site t).symm)

def xLow (s : CPU) := storeOneState .infinityX s
def xWritten (s : CPU) := storeZeroState .infinityX (xLow s)
def yLow (s : CPU) := storeOneState .infinityY (xWritten s)
def infinityStored (s : CPU) := storeZeroState .infinityYZ (yLow s)

structure StorePermissions (base : Addr) (s : CPU) : Prop where
  x : OnePermissions .infinityX base s
  xHigh : ZeroPermissions .infinityX (xLow s)
  y : OnePermissions .infinityY base (xWritten s)
  yz : ZeroPermissions .infinityYZ (yLow s)

structure PointStored (base : Addr) (s t : CPU) : Prop where
  memory : t.mem = infinityStores s.mem (s.reg 18#5) (base + BitVec.ofNat 64 riscvOneDelta)
  pc : t.pc = base + 0x116#64
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 18#5 = s.reg 18#5


theorem assemble_stores (s a b c d : CPU) (src : Addr)
    (ea : a.mem = BlsFp12Conjugate.copyWords s.mem (s.reg 18#5) src 6)
    (eb : b.mem = Crypto.HMACSHA256.ARM64.writeWords a.mem (a.reg 18#5 + 48#64) (fun _ => 0#64) 6)
    (ec : c.mem = BlsFp12Conjugate.copyWords b.mem (b.reg 18#5 + 96#64) src 6)
    (ed : d.mem = Crypto.HMACSHA256.ARM64.writeWords c.mem (c.reg 18#5 + 144#64) (fun _ => 0#64) 18)
    (x : a.reg 18#5 = s.reg 18#5) (xh : b.reg 18#5 = s.reg 18#5) (y : c.reg 18#5 = s.reg 18#5) :
    d.mem = infinityStores s.mem (s.reg 18#5) src := by
  rw [ed, ec, eb, ea, x, xh, y]
  rfl

set_option maxRecDepth 18000 in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
theorem store_effect {base : Addr} (s : CPU) (pc : s.pc = base + 0xac#64)
    (p : StorePermissions base s) : PointStored base s (infinityStored s) := by
  have a := one_store_exit .infinityX base s pc p.x.sourceValid p.x.destValid p.x.separate
  have b := zero_store_exit .infinityX base (xLow s) a.1
  have c := one_store_exit .infinityY base (xWritten s) b.1 p.y.sourceValid p.y.destValid p.y.separate
  have d := zero_store_exit .infinityYZ base (yLow s) c.1
  have x : (xLow s).reg 18#5 = s.reg 18#5 := a.2.2
  have xh := (zero_keeps_output .infinityX (xLow s)).trans x
  have y : (yLow s).reg 18#5 = s.reg 18#5 := c.2.2.trans xh
  refine ⟨?_, d.1, d.2.trans (c.2.1.trans (b.2.trans a.2.1)), (zero_keeps_output .infinityYZ (yLow s)).trans y⟩
  have aMem : (xLow s).mem = BlsFp12Conjugate.copyWords s.mem (s.reg 18#5) (base + BitVec.ofNat 64 riscvOneDelta) 6 :=
    (store_one .infinityX base s pc p.x.sourceValid p.x.destValid p.x.separate).1
  have bMem : (xWritten s).mem = Crypto.HMACSHA256.ARM64.writeWords (xLow s).mem
      ((xLow s).reg 18#5 + 48#64) (fun _ => 0#64) 6 := zero_output .infinityX (xLow s)
  have cMem : (yLow s).mem = BlsFp12Conjugate.copyWords (xWritten s).mem
      ((xWritten s).reg 18#5 + 96#64) (base + BitVec.ofNat 64 riscvOneDelta) 6 :=
    (store_one .infinityY base (xWritten s) b.1 p.y.sourceValid p.y.destValid p.y.separate).1
  have dMem : (infinityStored s).mem = Crypto.HMACSHA256.ARM64.writeWords (yLow s).mem
      ((yLow s).reg 18#5 + 144#64) (fun _ => 0#64) 18 := zero_output .infinityYZ (yLow s)
  change (xWritten s).reg 18#5 = s.reg 18#5 at xh
  exact assemble_stores s (xLow s) (xWritten s) (yLow s) (infinityStored s)
    (base + BitVec.ofNat 64 riscvOneDelta) aMem bMem cMem dMem x xh y

theorem infinity_stores_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xac#64) (pcT : t.pc = base + 0xac#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 18#5] s t)
    (ps : StorePermissions base s) (pt : StorePermissions base t) :
    ∃ events, events.length ≤ 400 ∧ Replay base s events (infinityStored s) ∧
      Replay base t events (infinityStored t) := by
  obtain ⟨e0, l0, s0, t0, same1⟩ := paired_one (base := base) .infinityX s t
    pcS
    pcT
    imageS imageT entryS entryT same ps.x pt.x
  obtain ⟨imageS1, entryS1⟩ := s0.keeps_code imageS entryS
  obtain ⟨imageT1, entryT1⟩ := t0.keeps_code imageT entryT
  obtain ⟨e1, l1, s1, t1, same2⟩ := paired_zero (base := base) .infinityX (xLow s) (xLow t)
    (one_store_exit .infinityX base _ pcS ps.x.sourceValid ps.x.destValid ps.x.separate).1
    (one_store_exit .infinityX base _ pcT pt.x.sourceValid pt.x.destValid pt.x.separate).1
    imageS1 imageT1 entryS1 entryT1 same1 ps.xHigh pt.xHigh
  obtain ⟨imageS2, entryS2⟩ := s1.keeps_code imageS1 entryS1
  obtain ⟨imageT2, entryT2⟩ := t1.keeps_code imageT1 entryT1
  obtain ⟨e2, l2, s2, t2, same3⟩ := paired_one (base := base) .infinityY (xWritten s) (xWritten t)
    (zero_store_exit .infinityX base (xLow s) (one_store_exit .infinityX base _ pcS ps.x.sourceValid ps.x.destValid ps.x.separate).1).1
    (zero_store_exit .infinityX base (xLow t) (one_store_exit .infinityX base _ pcT pt.x.sourceValid pt.x.destValid pt.x.separate).1).1
    imageS2 imageT2 entryS2 entryT2 same2 ps.y pt.y
  obtain ⟨imageS3, entryS3⟩ := s2.keeps_code imageS2 entryS2
  obtain ⟨imageT3, entryT3⟩ := t2.keeps_code imageT2 entryT2
  obtain ⟨e3, l3, s3, t3, _⟩ := paired_zero (base := base) .infinityYZ (yLow s) (yLow t)
    (one_store_exit .infinityY base _ (zero_store_exit .infinityX base (xLow s) (one_store_exit .infinityX base _ pcS ps.x.sourceValid ps.x.destValid ps.x.separate).1).1 ps.y.sourceValid ps.y.destValid ps.y.separate).1
    (one_store_exit .infinityY base _ (zero_store_exit .infinityX base (xLow t) (one_store_exit .infinityX base _ pcT pt.x.sourceValid pt.x.destValid pt.x.separate).1).1 pt.y.sourceValid pt.y.destValid pt.y.separate).1
    imageS3 imageT3 entryS3 entryT3 same3 ps.yz pt.yz
  exact ⟨e0 ++ e1 ++ e2 ++ e3, (by simp only [List.length_append]; omega),
    ((s0.append s1).append s2).append s3, ((t0.append t1).append t2).append t3⟩

#print axioms paired_one
#print axioms zero_keeps_output
#print axioms paired_zero
#print axioms assemble_stores
#print axioms store_effect
#print axioms infinity_stores_paired

end Crypto.BlsG2Uncompress.RISCV64
