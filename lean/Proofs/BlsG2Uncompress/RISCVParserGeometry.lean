import Proofs.BlsG2Uncompress.RISCVStable
import Proofs.BlsG2Uncompress.RISCVStatusReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpFromBytes.StandardRISCV64 (Image imageRegion radixRegion parserRegion constantRegion multiplyBase inputRegion outputRegion stackRegion scope)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

open Crypto.BlsG1Uncompress.RISCV64 (StandardParserCaller)
open Crypto.Baseline (Region)

def parserTarget (base : Addr) := base + BitVec.ofInt 64 riscvFromBytesDelta
def parserSite (high : Bool) : StatusSite := if high then .parseHigh else .parseLow
def parserResume (base : Addr) (high : Bool) := base + BitVec.ofNat 64 (parserSite high).offset
def parserSource (high : Bool) : Nat := if high then 288 else 336
def parserDestination (high : Bool) : Nat := if high then 48 else 0
def finiteParserWorking (s : CPU) : Region := ⟨s.reg 2#5 - 240#64, 624⟩

structure ParserAt (base : Addr) (s actual : CPU) (high : Bool) : Prop where
  source : actual.reg 10#5 = s.reg 2#5 + BitVec.ofNat 64 (parserSource high)
  dest : actual.reg 11#5 = s.reg 2#5 + BitVec.ofNat 64 (parserDestination high)
  stack : actual.reg 2#5 = s.reg 2#5
  resume : actual.reg 1#5 = parserResume base high
  pc : actual.pc = parserTarget base

/-- Placement conditions on actual entry memory; no global memory permission mask. -/
structure FiniteParserPlacement (base : Addr) (s : CPU) where
  room : 240 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 384 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (finiteParserWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (finiteParserWorking s).Contains p → s.mem.canWrite p 1 = true
  imageValid : ∀ i : Image, (imageRegion (parserTarget base) i).Valid
  image : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address (parserTarget base)) s
  executable : ∀ i : Image, s.mem.canExec (i.address (parserTarget base)) (Crypto.Keccak256.byteLength i.bytes + 2) = true
  codeAlign : (parserTarget base).toNat % 2 = 0
  multiplyAlign : (multiplyBase (parserTarget base)).toNat % 2 = 0
  returnAlign : ∀ high, (parserResume base high).toNat % 2 = 0
  radixAlign : (radixRegion (parserTarget base)).base.toNat % 8 = 0
  parserAlign : (parserRegion (parserTarget base)).base.toNat % 8 = 0
  constantAlign : (constantRegion (parserTarget base)).base.toNat % 8 = 0
  radixValid : (radixRegion (parserTarget base)).Valid
  parserValid : (parserRegion (parserTarget base)).Valid
  constantValid : (constantRegion (parserTarget base)).Valid
  imageApart : ∀ (i : Image) p, (imageRegion (parserTarget base) i).Contains p → ¬(finiteParserWorking s).Contains p
  radixApart : ∀ p, (radixRegion (parserTarget base)).Contains p → ¬(finiteParserWorking s).Contains p
  parserApart : ∀ p, (parserRegion (parserTarget base)).Contains p → ¬(finiteParserWorking s).Contains p
  constantApart : ∀ p, (constantRegion (parserTarget base)).Contains p → ¬(finiteParserWorking s).Contains p
  radixRead : ∀ p, (radixRegion (parserTarget base)).Contains p → s.mem.canRead p 1 = true
  parserRead : ∀ p, (parserRegion (parserTarget base)).Contains p → s.mem.canRead p 1 = true
  constantRead : ∀ p, (constantRegion (parserTarget base)).Contains p → s.mem.canRead p 1 = true
  radixReadonly : ∀ i < 48, let p := s.mem.perm ((radixRegion (parserTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  parserReadonly : ∀ i < 48, let p := s.mem.perm ((parserRegion (parserTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  constantReadonly : ∀ i < 56, let p := s.mem.perm ((constantRegion (parserTarget base)).base + BitVec.ofNat 64 i); (p.w && !p.x) = false
  radix : (readLimbs s.mem (radixRegion (parserTarget base)).base).value = Crypto.BlsFpFromBytes.radixSquared
  parser : readLimbs s.mem (parserRegion (parserTarget base)).base = Crypto.BlsFpNeg.modulusWords
  constants : readLimbs s.mem (constantRegion (parserTarget base)).base = Crypto.BlsFpNeg.modulusWords
  inverse : s.mem.read64 ((constantRegion (parserTarget base)).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {base : Addr} {s actual : CPU} {high : Bool}

structure ParserGeometry (s actual : CPU) : Prop where
  input : (inputRegion actual).Valid
  output : (outputRegion actual).Valid
  stack : (stackRegion actual).Valid
  stackInput : (stackRegion actual).Disjoint (inputRegion actual)
  outputInput : (outputRegion actual).Disjoint (inputRegion actual)
  stackOutput : (stackRegion actual).Disjoint (outputRegion actual)
  inputAlign : (inputRegion actual).base.toNat % 8 = 0
  outputAlign : (outputRegion actual).base.toNat % 8 = 0
  inputInside : ∀ p, (inputRegion actual).Contains p → (finiteParserWorking s).Contains p
  outputInside : ∀ p, (outputRegion actual).Contains p → (finiteParserWorking s).Contains p
  stackInside : ∀ p, (stackRegion actual).Contains p → (finiteParserWorking s).Contains p

theorem parser_geometry (regs : ParserAt base s actual high) (placement : FiniteParserPlacement base s) :
    ParserGeometry s actual := by
  have room := placement.room
  have upper := placement.upper
  have align := placement.stackAlign
  have src : parserSource high + 48 ≤ 384 ∧ 288 ≤ parserSource high ∧ parserSource high % 8 = 0 := by
    cases high <;> decide
  have dst : parserDestination high ≤ 48 ∧ parserDestination high % 8 = 0 := by
    cases high <;> decide
  have add (n : Nat) (fits : n < 384) :
      (s.reg 2#5 + BitVec.ofNat 64 n).toNat = (s.reg 2#5).toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have sub := Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 240 room
  constructor <;>
    simp only [inputRegion, outputRegion, stackRegion, finiteParserWorking, regs.source, regs.dest,
      regs.stack, Region.Valid, Region.Disjoint, Region.Contains, sub, add _ (by omega : parserSource high < 384),
      add _ (by omega : parserDestination high < 384)] <;> intros <;> omega

theorem finite_parser_caller (regs : ParserAt base s actual high)
    (placement : FiniteParserPlacement base s) (run : Stable s actual) :
    StandardParserCaller (parserTarget base) actual := by
  have regions := parser_geometry regs placement
  have scopeSep : ∀ p, (scope (parserTarget base) actual).shared p → ¬(scope (parserTarget base) actual).exclusive p := by
    intro p shared exclusive
    change (∃ i : Image, (imageRegion (parserTarget base) i).Contains p) ∨
      (constantRegion (parserTarget base)).Contains p ∨ (radixRegion (parserTarget base)).Contains p ∨
      (parserRegion (parserTarget base)).Contains p ∨ (inputRegion actual).Contains p at shared
    change (outputRegion actual).Contains p ∨ (stackRegion actual).Contains p at exclusive
    rcases exclusive with out | stk
    · have inWork := regions.outputInside p out
      rcases shared with ⟨i, hit⟩ | hit | hit | hit | hit
      · exact placement.imageApart i p hit inWork
      · exact placement.constantApart p hit inWork
      · exact placement.radixApart p hit inWork
      · exact placement.parserApart p hit inWork
      · exact regions.outputInput p ⟨out, hit⟩
    · have inWork := regions.stackInside p stk
      rcases shared with ⟨i, hit⟩ | hit | hit | hit | hit
      · exact placement.imageApart i p hit inWork
      · exact placement.constantApart p hit inWork
      · exact placement.radixApart p hit inWork
      · exact placement.parserApart p hit inWork
      · exact regions.stackInput p ⟨stk, hit⟩
  have stackRadix : (stackRegion actual).Disjoint (radixRegion (parserTarget base)) := by
    intro p hit
    exact placement.radixApart p hit.2 (regions.stackInside p hit.1)
  have inv : actual.mem.read64 ((constantRegion (parserTarget base)).base + 48#64) =
      s.mem.read64 ((constantRegion (parserTarget base)).base + 48#64) := by
    apply run.readonly_word
    intro i
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placement.constantReadonly (48 + i.val) (by have := i.isLt; omega)
  exact {
    pc := regs.pc
    image := fun i => (run.keeps_executable_image (placement.image i) (placement.executable i)).1
    imageValid := placement.imageValid
    executable := fun i => run.keeps_exec _ _ (placement.executable i)
    codeAlign := placement.codeAlign
    multiplyAlign := placement.multiplyAlign
    stackAlign := by rw [regs.stack]; exact placement.stackAlign
    returnAlign := by rw [regs.resume]; exact placement.returnAlign high
    radixAlign := placement.radixAlign
    inputAlign := regions.inputAlign
    parserAlign := placement.parserAlign
    outputAlign := regions.outputAlign
    constantAlign := placement.constantAlign
    stackRoom := by rw [regs.stack]; exact placement.room
    stackValid := regions.stack
    inputValid := regions.input
    radixValid := placement.radixValid
    outputValid := regions.output
    parserValid := placement.parserValid
    constantValid := placement.constantValid
    stackInput := regions.stackInput
    outputInput := regions.outputInput
    stackRadix := stackRadix
    stackOutput := regions.stackOutput
    scopeSeparated := scopeSep
    readInput := fun p hit => run.keeps_read p 1 (placement.workingRead _ (regions.inputInside p hit))
    readRadix := fun p hit => run.keeps_read p 1 (placement.radixRead p hit)
    readConstants := fun p hit => run.keeps_read p 1 (placement.constantRead p hit)
    readParser := fun p hit => run.keeps_read p 1 (placement.parserRead p hit)
    readStack := fun p hit => run.keeps_read p 1 (placement.workingRead _ (regions.stackInside p hit))
    writeStack := fun p hit => run.keeps_write p 1 (placement.workingWrite _ (regions.stackInside p hit))
    writeOutput := fun p hit => run.keeps_write p 1 (placement.workingWrite _ (regions.outputInside p hit))
    radix := (congrArg (·.value) (run.readonly_limbs _ placement.radixReadonly)).trans placement.radix
    parser := (run.readonly_limbs _ placement.parserReadonly).trans placement.parser
    constants := (run.readonly_limbs _ (fun i hi => placement.constantReadonly i (by omega))).trans placement.constants
    inverse := inv.trans placement.inverse }

#print axioms parser_geometry
#print axioms finite_parser_caller

end Crypto.BlsG2Uncompress.RISCV64
