import Proofs.KzgFrInverse.X86RoundGrants

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.Kzg.FrMul (x86ModulusOffset pack)
open Crypto.Kzg.FrMul.X86_64 (Inputs correctionConstants constantWord pushed wordsAt pack_words pushed_words pushed_byte scratchRegion
  poolRegion rightRegion DataPermitted)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

theorem pushed_word {s : Cpu} (r : Region) (valid : r.Valid) (scratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (pushed s).mem.readSize .q (r.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have inside : r.Contains p := by
    dsimp [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have outside : ¬(scratchRegion s).Contains p := fun h => apart p ⟨h, inside⟩
  have stable := pushed_byte s p (caller_outside_delta _ scratch p outside)
  have value := read8_of_cell _ stable
  simpa only [byteView_read] using value

structure InputsReady (site : ProductSite) (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset
  live : s.ms = none
  target : canonical (productBase base) = true
  memory : RoundMemory base a s

theorem RoundMemory.pool_apart_link {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s) :
    (callLink s).Disjoint (poolRegion (multiplyAddress base)) := by
  intro p inside
  apply r.poolSeparate p ⟨?_, inside.2⟩
  exact regionSlice_inside _ 40 8 r.span (by change 48 ≤ 112; decide) p (local_link s ▸ inside.1)

theorem RoundMemory.pool_apart_scratch {base : Val} {a : Authority} {s : Cpu} (r : RoundMemory base a s) :
    (productScratch s).Disjoint (poolRegion (multiplyAddress base)) := by
  intro p inside
  exact r.poolSeparate p ⟨regionSlice_inside _ 0 40 r.span (by change 40 ≤ 112; decide) p inside.1, inside.2⟩

private theorem read_after_write64 (m : Mem) (link : Region) (valid : link.Valid) (size : link.bytes = 8)
    (value : Val) (r : Region) (readable : r.Valid) (separate : link.Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (m.writeSize .q link.base value).readSize .q (r.base + BitVec.ofNat 64 off) =
      m.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have held : r.Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ readable _ (by omega)
  have outside : ¬link.Contains p := fun inside => separate p ⟨inside, held⟩
  have distance := caller_outside_delta link valid p outside
  rw [size] at distance
  have stable := Crypto.ARM64.Imported.write64_cells_outside (byteView m) link.base p value distance
  rw [← Crypto.X86_64.byteView_write64] at stable
  have bytes := read8_of_cell _ stable
  simpa only [byteView_read] using bytes

theorem InputsReady.linked_read {site : ProductSite} {base : Val} {a : Authority} {s : Cpu}
    (ready : InputsReady site base a s) (r : Region) (valid : r.Valid)
    (separate : (callLink s).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (site.callee s).mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [site.callee_memory ready.pc ready.live ready.target]
  exact read_after_write64 s.mem (callLink s) ready.memory.call_extent rfl (site.return base) r valid separate off fits

theorem InputsReady.product_inputs {site : ProductSite} {base : Val} {a : Authority} {s : Cpu}
    (ready : InputsReady site base a s) : Inputs (site.callee s) (productBase base) := by
  let u := site.callee s
  let r := poolRegion (multiplyAddress base)
  have enter := site.enter ready.pc ready.live ready.target
  have regions := site.regions enter
  have footprint := (ready.memory.product_areas site regions).1
  have poolAway : (scratchRegion u).Disjoint r := regions.scratch.symm ▸ ready.memory.pool_apart_scratch
  have word (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord (pushed u) (productBase base) off = constantWord s (productBase base) off := by
    have keep := (pushed_word r ready.memory.pool footprint.scratch poolAway off fits).trans
      (ready.linked_read r ready.memory.pool ready.memory.pool_apart_link off fits)
    change (pushed u).mem.readSize .q (multiplyAddress base + BitVec.ofNat 64 x86ModulusOffset + BitVec.ofNat 64 off) =
      s.mem.readSize .q (multiplyAddress base + BitVec.ofNat 64 x86ModulusOffset + BitVec.ofNat 64 off) at keep
    unfold constantWord
    simpa only [multiplyAddress, BitVec.add_assoc, ← BitVec.ofNat_add] using keep
  have constants : correctionConstants (pushed u) (productBase base) = correctionConstants s (productBase base) := by
    simp only [correctionConstants, word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  refine ⟨enter.live, enter.pc, ?_, (word 32 (by decide)).trans ready.memory.inverseMatch, ?_⟩
  · rw [constants]
    exact ready.memory.modulusMatch
  · change pack (wordsAt (pushed u).mem (rightRegion u).base) < _
    rw [pushed_words footprint.right footprint.scratch footprint.rightSeparate (by change 32 ≤ 32; decide), pack_words]
    have right : (callLink s).Disjoint (rightRegion u) :=
      regions.right.symm ▸ ready.memory.call_separate_right site
    have limb (i : Nat) (fits : i + 8 ≤ 32) :
        u.mem.readSize .q ((rightRegion u).base + BitVec.ofNat 64 i) =
          s.mem.readSize .q ((rightRegion u).base + BitVec.ofNat 64 i) :=
      ready.linked_read (rightRegion u) footprint.right right i fits
    have low : u.mem.readSize .q (rightRegion u).base = s.mem.readSize .q (rightRegion u).base := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using limb 0 (by decide)
    have same : readLimbs u.mem (rightRegion u).base = readLimbs s.mem (rightRegion u).base := by
      have a : u.mem.readSize .q ((rightRegion u).base + 8#64) = _ := limb 8 (by decide)
      have b : u.mem.readSize .q ((rightRegion u).base + 16#64) = _ := limb 16 (by decide)
      have c : u.mem.readSize .q ((rightRegion u).base + 24#64) = _ := limb 24 (by decide)
      simp only [readLimbs, ← Crypto.X86_64.byteView_read64, low, a, b, c]
    rw [same]
    have exactRight : (rightRegion u).base = (localRight site s).base := congrArg Region.base regions.right
    rw [exactRight]
    cases site
    · change (readLimbs s.mem (localAccumulator s).base).value < _
      rw [local_acc_address]
      exact ready.memory.accumulatorCanonical
    · change (readLimbs s.mem (localCopy s).base).value < _
      rw [local_copy_address]
      exact ready.memory.copyCanonical

end Crypto.Kzg.FrInverse.X86_64
