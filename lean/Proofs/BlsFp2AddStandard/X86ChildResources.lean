import Proofs.BlsFp2AddStandard.X86Resources

namespace Crypto.BlsFp2AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpAdd.X86_64.Standard (entryResultAddr entryInputAddr entryRightAddr stackAddr fieldRegion stackRegion callScope)

set_option maxRecDepth 10000

structure Ready {sha : Bool} {base : Val} (c : Call sha base) (hi : Bool) (s : Cpu) : Prop where
  pc : s.rip = childBase sha base
  code : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (childBase sha base) s
  live : s.ms = none
  stack : stackAddr s = (frame c.cpu).base
  returnMatches : s.mem.readSize .q (stackAddr s) = resume base hi
  returnCanonical : canonical (resume base hi) = true
  a : entryInputAddr s = (lane (left c.cpu) hi).base
  b : entryRightAddr s = (lane (right c.cpu) hi).base
  out : entryResultAddr s = (lane (dst c.cpu) hi).base
  valueA : memoryWords s (lane (left c.cpu) hi).base = memoryWords c.cpu (lane (left c.cpu) hi).base
  valueB : memoryWords s (lane (right c.cpu) hi).base = memoryWords c.cpu (lane (right c.cpu) hi).base
  poolMatches : memoryWords s (pool sha base).base = modulusWords

private theorem inner_link {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool}
    {s : Cpu} (h : Ready c hi s) : stackRegion s = ⟨(frame c.cpu).base, 8⟩ := by
  unfold stackRegion
  rw [h.stack]

theorem link_inside {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool}
    {s : Cpu} (h : Ready c hi s) {p : Val} (contains : (stackRegion s).Contains p) :
    (frame c.cpu).Contains p := by
  rw [inner_link h] at contains
  exact ⟨contains.1, by have bound := contains.2; change _ < _ + 32; change p.toNat < (frame c.cpu).base.toNat + 8 at bound; omega⟩

theorem words_same (s t : Cpu) (r : Region) (length : r.bytes = 48) (valid : r.Valid)
    (holds : ∀ p, r.Contains p → t.mem.read p = s.mem.read p) : memoryWords t r.base = memoryWords s r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) :
      t.mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact holds _ (caller_region_contains_offset r valid _ (by omega))
  have w0 := word 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have w1 : t.mem.readSize .q (r.base + 8) = s.mem.readSize .q (r.base + 8) := word 8 (by decide)
  have w2 : t.mem.readSize .q (r.base + 16) = s.mem.readSize .q (r.base + 16) := word 16 (by decide)
  have w3 : t.mem.readSize .q (r.base + 24) = s.mem.readSize .q (r.base + 24) := word 24 (by decide)
  have w4 : t.mem.readSize .q (r.base + 32) = s.mem.readSize .q (r.base + 32) := word 32 (by decide)
  have w5 : t.mem.readSize .q (r.base + 40) = s.mem.readSize .q (r.base + 40) := word 40 (by decide)
  unfold memoryWords
  rw [w0, w1, w2, w3, w4, w5]

def childAuthority {sha : Bool} {base : Val} (c : Call sha base) (s : Cpu) : Authority :=
  ⟨fun p => (clipped c).readable p ∧ (callScope (childBase sha base) s).protected p,
   fun p => (clipped c).writable p ∧ (fieldRegion (entryResultAddr s)).Contains p,
   fun p => (clipped c).executable p ∧ (scalarRegion sha base).Contains p⟩

theorem child_subset {sha : Bool} {base : Val} (c : Call sha base) (s : Cpu) :
    Subset (childAuthority c s) (clipped c) :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

def child_call {sha : Bool} {base : Val} {c : Call sha base} {hi : Bool}
    {s : Cpu} (h : Ready c hi s) : ScalarCall (childBase sha base) := by
  let a := lane (left c.cpu) hi
  let b := lane (right c.cpu) hi
  let out := lane (dst c.cpu) hi
  have shapeA : fieldRegion (entryInputAddr s) = a := by rw [h.a]; rfl
  have shapeB : fieldRegion (entryRightAddr s) = b := by rw [h.b]; rfl
  have shapeOut : fieldRegion (entryResultAddr s) = out := by rw [h.out]; rfl
  have onA : ∀ p, (fieldRegion (entryInputAddr s)).Contains p → (left c.cpu).Contains p := by
    rw [shapeA]
    exact fun _ => lane_member rfl c.leftExtent
  have onB : ∀ p, (fieldRegion (entryRightAddr s)).Contains p → (right c.cpu).Contains p := by
    rw [shapeB]
    exact fun _ => lane_member rfl c.rightExtent
  have onOut : ∀ p, (fieldRegion (entryResultAddr s)).Contains p → (dst c.cpu).Contains p := by
    rw [shapeOut]
    exact fun _ => lane_member rfl c.dstExtent
  have stackValid : (stackRegion s).Valid := by
    rw [inner_link h]
    have valid := c.stackExtent
    unfold Region.Valid at valid ⊢
    change (frame c.cpu).base.toNat + 8 ≤ 2^64
    change (frame c.cpu).base.toNat + 32 ≤ 2^64 at valid
    omega
  have canStack : (stackAddr s).toNat % 16 = 8 := by
    rw [h.stack]
    change (c.cpu.regs.get .rsp - 32#64).toNat % 16 = 8
    have fit : 32#64 ≤ c.cpu.regs.get .rsp := BitVec.le_def.mpr c.stackNoWrap
    rw [BitVec.toNat_sub_of_le fit]
    change ((c.cpu.regs.get .rsp).toNat - 32) % 16 = 8
    have := c.stackNoWrap
    have := c.alignedSP
    omega
  refine {
    cpu := s, authority := childAuthority c s, pc := h.pc, code := h.code, live := h.live,
    stackAligned := canStack, resultAligned := h.out ▸ ?_, rightAligned := h.b ▸ ?_, inputAligned := h.a ▸ ?_,
    returnCanonical := h.returnMatches ▸ h.returnCanonical, codeExtent := c.scalarExtent,
    constantExtent := c.poolExtent, constantMatch := h.poolMatches, leftValid := ?_, rightValid := ?_,
    linkExtent := stackValid, resultExtent := shapeOut ▸ ?_, inputExtent := shapeA ▸ ?_, rightExtent := shapeB ▸ ?_,
    separatesLeft := ?_, separatesRight := ?_, separatesCode := ?_, separatesConstant := ?_, separatesLink := ?_,
    codeAccess := ?_, constantAccess := ?_, linkAccess := ?_, inputAccess := ?_, rightAccess := ?_,
    readableResult := ?_, writable := ?_,
    permissions := ⟨fun _ grant => grant.2, fun _ grant => grant.2, fun _ grant => .inl (.inl (.inl grant.2))⟩,
    executableReadOnly := fun p exe wr => executable_read_only c p exe.1 wr.1 }
  · exact lane_aligned c.alignedOut hi
  · exact lane_aligned c.alignedRight hi
  · exact lane_aligned c.alignedLeft hi
  · rw [h.a, h.valueA]; exact c.canonicalLeft hi
  · rw [h.b, h.valueB]; exact c.canonicalRight hi
  · exact lane_valid rfl c.dstExtent hi
  · exact lane_valid rfl c.leftExtent hi
  · exact lane_valid rfl c.rightExtent hi
  · exact fun p ⟨first, second⟩ => c.outputLeft p ⟨onOut p first, onA p second⟩
  · exact fun p ⟨first, second⟩ => c.outputRight p ⟨onOut p first, onB p second⟩
  · exact fun p ⟨first, second⟩ => c.outputScalar p ⟨onOut p first, second⟩
  · exact fun p ⟨first, second⟩ => c.outputPool p ⟨onOut p first, second⟩
  · exact fun p ⟨first, second⟩ => c.stackDst p ⟨link_inside h second, onOut p first⟩
  · intro p hit
    have grant := c.execScalar p hit
    exact ⟨grant.1, ⟨grant.2, .inr hit⟩, hit⟩
  · intro p hit
    have grant := c.readPool p hit
    exact ⟨grant.1, ⟨grant.2, .inl (.inr (.inr (.inl hit)))⟩, .inl (.inl (.inr (.inr hit)))⟩
  · intro p hit
    have frameHit := link_inside h hit
    have grant := c.readFrame p frameHit
    exact ⟨grant.1, ⟨grant.2, .inr (.inl frameHit)⟩, .inl (.inl (.inr (.inl hit)))⟩
  · intro p hit
    have address := onA p hit
    have grant := c.readLeft p address
    exact ⟨grant.1, ⟨grant.2, .inl (.inr (.inr (.inr (.inl address))))⟩,
      .inl (.inr ⟨.inl hit, fun overlap => c.outputLeft p ⟨onOut p overlap, address⟩⟩)⟩
  · intro p hit
    have address := onB p hit
    have grant := c.readRight p address
    exact ⟨grant.1, ⟨grant.2, .inl (.inr (.inr (.inr (.inr (.inl address)))))⟩,
      .inl (.inr ⟨.inr hit, fun overlap => c.outputRight p ⟨onOut p overlap, address⟩⟩)⟩
  · intro p hit
    have grant := c.readOut p (onOut p hit)
    exact ⟨grant.1, ⟨grant.2, .inr (.inr (onOut p hit))⟩, .inr hit⟩
  · intro p hit
    have grant := c.writeOut p (onOut p hit)
    exact ⟨grant.1, ⟨grant.2, .inr (onOut p hit)⟩, hit⟩

end Crypto.BlsFp2AddStandard.X86_64
