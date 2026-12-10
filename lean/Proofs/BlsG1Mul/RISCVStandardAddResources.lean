import Proofs.BlsG1Mul.RISCVStandardAddClip

namespace Crypto.BlsG1Add.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read restricted_write restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.RISCV64 (add_placed_view add_view_permissions)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure UnscopedResources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  placed : Placed cpu cpu
  sourceValid : ∀ second, (pointRegion (source (layout cpu) second)).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion cpu op).Valid
  oneValid : (oneRegion cpu).Valid
  codeValid : ∀ r, (extent cpu r).Valid
  stackSource : ∀ second, (stackRegion cpu).Disjoint (pointRegion (source (layout cpu) second))
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion cpu op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion cpu)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (extent cpu r)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion cpu op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion cpu)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (extent cpu r)
  aliases : ∀ second, (layout cpu).destination = source (layout cpu) second ∨
    (pointRegion (layout cpu).destination).Disjoint (pointRegion (source (layout cpu) second))
  readSource : ∀ second, ReadWindow (pointRegion (source (layout cpu) second)) cpu.mem
  readStack : ReadWindow (stackRegion cpu) cpu.mem
  readPool : ∀ op, ReadWindow (poolRegion cpu op) cpu.mem
  readOne : ReadWindow (oneRegion cpu) cpu.mem
  writeStack : WriteWindow (stackRegion cpu) cpu.mem
  writeOutput : WriteWindow (pointRegion (layout cpu).destination) cpu.mem
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  returnAligned : (cpu.reg 1).toNat % 2 = 0
  sourceAligned : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  outputAligned : (layout cpu).destination.toNat % 8 = 0
  canonical : ∀ side i, inputValue (layout cpu) cpu.mem side i < modulus
  oneMatches : (readWords cpu.mem (oneRegion cpu).base).value = 2^384 % modulus
  modulusMatches : ∀ op, readWords cpu.mem (poolRegion cpu op).base = modulusWords
  inverseMatches : cpu.mem.read64 ((poolRegion cpu .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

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
           placed := add_placed_view c.cpu c.placed c.codeValid
           permissions := add_view_permissions c.cpu
           sourceValid := c.sourceValid
           outputValid := c.outputValid
           stackValid := c.stackValid
           poolValid := c.poolValid
           oneValid := c.oneValid
           codeValid := c.codeValid
           stackSource := c.stackSource
           stackOutput := c.stackOutput
           stackPool := c.stackPool
           stackOne := c.stackOne
           stackCode := c.stackCode
           outPool := c.outPool
           outOne := c.outOne
           outCode := c.outCode
           aliases := c.aliases
           readSource := ?_
           readStack := ?_
           readPool := ?_
           readOne := ?_
           writeStack := ?_
           writeOutput := ?_
           stackAligned := c.stackAligned
           returnAligned := c.returnAligned
           sourceAligned := c.sourceAligned
           outputAligned := c.outputAligned
           canonical := ?_
           oneMatches := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro side
    apply window_read _ (c.sourceValid side) (c.readSource side)
    intro p inside
    by_cases output : (pointRegion (layout c.cpu).destination).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨⟨side,inside⟩, output⟩))
  · exact window_read _ c.stackValid c.readStack (fun _ h => .inr (.inr h))
  · intro op
    exact window_read _ (c.poolValid op) (c.readPool op) (fun _ h => .inl (.inr (.inl (.inl ⟨op,h⟩))))
  · exact window_read _ c.oneValid c.readOne (fun _ h => .inl (.inr (.inl (.inr h))))
  · exact window_write _ c.stackValid c.writeStack (fun _ h => .inr h)
  · exact window_write _ c.outputValid c.writeOutput (fun _ h => .inl h)
  · intro side i
    simpa [inputValue, Crypto.BlsFp2Mul.fieldValue, readWords, restricted_read64, small, sc] using c.canonical side i
  · simpa [readWords, restricted_read64, small, sc] using c.oneMatches
  · intro op
    simpa [readWords, restricted_read64, small, sc] using c.modulusMatches op
  · simpa [small, sc, restricted_read64] using c.inverseMatches

theorem child_of_resources {base : Addr} (entry : CPU) (c : UnscopedResources base)
    (placement : c.cpu.pc = Crypto.BlsG1Mul.Standard.RISCV64.addBase entry.pc) :
    ∃ out events, Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt entry) c.cpu events out ∧
      Crypto.BlsG1Double.pointValue out.mem (layout c.cpu).destination =
        Crypto.BlsG1Add.reference (firstPoint c.cpu) (secondPoint c.cpu) ∧
      Crypto.BlsG1Double.RISCV64.ReturnFacts c.cpu out ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, ¬(scopeAt c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) := by
  exact Crypto.BlsG1Mul.Standard.RISCV64.add_child entry c.cpu (clipped c)
    (scopeAt c.cpu) rfl placement

#print axioms child_of_resources
#print axioms clipped
end Crypto.BlsG1Add.Standard.RISCV64
