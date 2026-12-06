import Proofs.KzgShiftVals.X86Resources
import Proofs.KzgShiftVals.ARMMemory
import Proofs.X86_64.Memory64

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Kzg.FrInverse.X86_64 (pushed_word ProductAreas)
open Crypto.Kzg.FrMul.X86_64 (Inputs pushed poolRegion constantWord correctionConstants pushed_words
  rightRegion scratchRegion pack_words wordsAt)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def MemoryFrame (a b : Mem) (allowed : Val → Prop) : Prop :=
  ∀ p, ¬allowed p → (byteView b).cells p = (byteView a).cells p

theorem MemoryFrame.trans {a b c : Mem} {allowed : Val → Prop}
    (first : MemoryFrame a b allowed) (second : MemoryFrame b c allowed) :
    MemoryFrame a c allowed :=
  fun p h => (second p h).trans (first p h)

theorem MemoryFrame.weaken {a b : Mem} {one many : Val → Prop}
    (f : MemoryFrame a b one) (more : ∀ p, one p → many p) : MemoryFrame a b many :=
  fun p h => f p (mt (more p) h)

theorem MemoryFrame.read_word {a b : Mem} {allowed : Val → Prop} (f : MemoryFrame a b allowed)
    {r : Region} (valid : r.Valid) (away : ∀ p, r.Contains p → ¬allowed p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    b.readSize .q (r.base + BitVec.ofNat 64 off) = a.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  apply f
  apply away
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

theorem MemoryFrame.read_scalar {a b : Mem} {allowed : Val → Prop} (f : MemoryFrame a b allowed)
    {r : Region} (valid : r.Valid) (span : 32 ≤ r.bytes) (away : ∀ p, r.Contains p → ¬allowed p) :
    readLimbs b r.base = readLimbs a r.base := by
  exact Crypto.Kzg.ShiftVals.ARM64.read_unchanged valid span (fun p h => f p (away p h))

theorem fixed_untouched {base : Val} (c : Invocation base) {r : Region} (member : r ∈ fixedRegions base c.cpu)
    (p : Val) (inside : r.Contains p) : ¬(scope base c.cpu c.n).exclusive p := by
  rintro (stack | values)
  · exact c.stackFixed r member p ⟨stack, inside⟩
  · exact c.valuesFixed r member p ⟨values, inside⟩

theorem child_inputs {base : Val} (c : Invocation base) (s : Cpu)
    (pc : s.rip = multiplyBase base) (live : s.ms = none)
    (sp : s.regs.get .rsp = (powerArea c.cpu).base - 8#64)
    (ambient : MemoryFrame c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (footprint : ProductAreas s) (right : (readLimbs s.mem (rightRegion s).base).value < modulus) :
    Inputs s (multiplyBase base) := by
  let pool := poolRegion (multiplyBase base)
  have present : pool ∈ fixedRegions base c.cpu := by simp [pool, fixedRegions]
  have separate : (scratchRegion s).Disjoint pool := by
    rw [inner_spill sp]
    exact fun p h => fixed_untouched c present p h.2
      (Or.inl (area_inside c (by decide : 0 + 40 ≤ 136) p h.1))
  have word (off : Nat) (width : off + 8 ≤ 40) :
      constantWord (pushed s) (multiplyBase base) off = constantWord c.cpu (multiplyBase base) off := by
    have one := pushed_word pool (c.fixedValid _ present) footprint.scratch separate off width
    have two := ambient.read_word (c.fixedValid _ present) (fixed_untouched c present) off width
    simpa only [constantWord, pool, poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using one.trans two
  have constants : correctionConstants (pushed s) (multiplyBase base) =
      correctionConstants c.cpu (multiplyBase base) := by
    simp only [correctionConstants, word 0 (by decide), word 8 (by decide), word 16 (by decide), word 24 (by decide)]
  have value := pushed_words footprint.right footprint.scratch footprint.rightSeparate (by change 32 ≤ 32; decide)
  refine ⟨live, pc, ?_, (word 32 (by decide)).trans c.inverse, ?_⟩
  · rw [constants]
    exact c.modulusBytes
  · change pack (wordsAt (pushed s).mem (rightRegion s).base) < modulus
    rw [value, pack_words]
    exact right

end Crypto.Kzg.ShiftVals.X86_64
