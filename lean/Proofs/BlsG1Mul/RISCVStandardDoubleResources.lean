import Proofs.BlsG1Mul.RISCVStandardDoubleClip

namespace Crypto.BlsG1Double.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

structure UnscopedResources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  sourceValid : (pointRegion (layout cpu).source).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion cpu op).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : (stackRegion cpu).Disjoint (pointRegion (layout cpu).source)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  aliases : (layout cpu).destination = (layout cpu).source ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (layout cpu).source)
  readSource : ReadWindow (pointRegion (layout cpu).source) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : (layout cpu).source.toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ i, inputValue (layout cpu) cpu.mem i < modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsG1Double.Standard.RISCV64

namespace Crypto.BlsG1Double.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointRegion inputValue)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read restricted_write restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.RISCV64 (double_placed_view double_view_permissions)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem window_read {s : CPU} (r : Region) (valid : r.Valid)
    (grant : ReadWindow r s.mem)
    (held : ∀ p, r.Contains p → (scopeAt s).protected p) :
    ReadWindow r (view (scopeAt s) s).mem := by
  intro i aligned fits
  have h : ∀ j < 8, (scopeAt s).protected (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset r valid _ (by omega))
  have same := restricted_read (scope := scopeAt s) (m := s.mem) h
  have prior := grant i aligned fits
  simpa only [view_mem, Access.permitted, Crypto.RISCV64.Width.bytes, same] using prior

private theorem window_write {s : CPU} (r : Region) (valid : r.Valid)
    (grant : WriteWindow r s.mem)
    (held : ∀ p, r.Contains p → (scopeAt s).exclusive p) :
    WriteWindow r (view (scopeAt s) s).mem := by
  intro i aligned fits
  have h : ∀ j < 8, (scopeAt s).exclusive (r.base + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact held _ (caller_region_contains_offset r valid _ (by omega))
  have same := restricted_write (scope := scopeAt s) (m := s.mem) h
  have prior := grant i aligned fits
  simpa only [view_mem, Access.permitted, Crypto.RISCV64.Width.bytes, same] using prior

noncomputable def clipped {base : Addr} (c : UnscopedResources base) : Invocation base := by
  let sc := scopeAt c.cpu
  let small := view sc c.cpu
  refine { cpu := small
           pc := c.pc
           placed := double_placed_view c.cpu c.placed c.codeValid
           permissions := double_view_permissions c.cpu
           sourceValid := c.sourceValid
           outputValid := c.outputValid
           stackValid := c.stackValid
           poolValid := c.poolValid
           codeValid := c.codeValid
           stackSource := c.stackSource
           stackOutput := c.stackOutput
           stackPool := c.stackPool
           stackCode := c.stackCode
           outPool := c.outPool
           outCode := c.outCode
           aliases := c.aliases
           readSource := ?_
           readStack := ?_
           readPool := ?_
           writeStack := ?_
           writeOutput := ?_
           stackAligned := c.stackAligned
           returnAligned := c.returnAligned
           sourceAligned := c.sourceAligned
           outputAligned := c.outputAligned
           canonical := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · apply window_read _ c.sourceValid c.readSource
    intro p inside
    by_cases output : (pointRegion (layout c.cpu).destination).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨inside, output⟩))
  · exact window_read _ c.stackValid c.readStack (fun _ h => .inr (.inr h))
  · intro op
    exact window_read _ (c.poolValid op) (c.readPool op) (fun _ h => .inl (.inr (.inl ⟨op,h⟩)))
  · exact window_write _ c.stackValid c.writeStack (fun _ h => .inr h)
  · exact window_write _ c.outputValid c.writeOutput (fun _ h => .inl h)
  · intro i
    simpa [inputValue, Crypto.BlsFp2Mul.fieldValue, readWords, restricted_read64, small, sc] using c.canonical i
  · intro op
    simpa [readWords, restricted_read64, small, sc] using c.modulusMatches op
  · simpa [small, sc, restricted_read64] using c.inverseMatches

theorem child_of_resources {base : Addr} (entry : CPU) (c : UnscopedResources base)
    (placement : c.cpu.pc = Crypto.BlsG1Mul.Standard.RISCV64.doubleBase entry.pc) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt entry) c.cpu events out ∧
      Crypto.BlsG1Double.pointValue out.mem (layout c.cpu).destination =
        Crypto.BlsG1Double.reference (Crypto.BlsG1Double.readPoint c.cpu.mem (layout c.cpu).source) ∧
      ReturnFacts c.cpu out ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) := by
  exact Crypto.BlsG1Mul.Standard.RISCV64.double_child entry c.cpu (clipped c)
    (scopeAt c.cpu) rfl placement

#print axioms child_of_resources
#print axioms clipped
end Crypto.BlsG1Double.Standard.RISCV64
