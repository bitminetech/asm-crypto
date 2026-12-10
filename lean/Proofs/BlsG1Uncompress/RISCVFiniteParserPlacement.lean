import Proofs.BlsG1Uncompress.RISCVFiniteParserGeometry
import Proofs.BlsG1Uncompress.RISCVParserStandardView

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFpFromBytes.StandardRISCV64 (Image imageRegion radixRegion parserRegion constantRegion multiplyBase inputRegion outputRegion stackRegion scope)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

/-- Placement conditions on actual entry memory; no global memory permission mask. -/
structure FiniteParserPlacement (base : Addr) (s : CPU) where
  room : 240 ≤ (s.reg 2#5).toNat
  upper : (s.reg 2#5).toNat + 192 ≤ 2^64
  stackAlign : (s.reg 2#5).toNat % 16 = 0
  workingRead : ∀ p, (finiteParserWorking s).Contains p → s.mem.canRead p 1 = true
  workingWrite : ∀ p, (finiteParserWorking s).Contains p → s.mem.canWrite p 1 = true
  imageValid : ∀ i : Image, (imageRegion (parserTarget base) i).Valid
  image : ∀ i : Image, Crypto.Poly1305.RISCV64.loaded i.bytes (i.address (parserTarget base)) s
  executable : ∀ i : Image, s.mem.canExec (i.address (parserTarget base)) (Crypto.Keccak256.byteLength i.bytes + 2) = true
  codeAlign : (parserTarget base).toNat % 2 = 0
  multiplyAlign : (multiplyBase (parserTarget base)).toNat % 2 = 0
  returnAlign : (parserResume base).toNat % 2 = 0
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

theorem finite_parser_caller {base : Addr} {s : CPU} {events : List (List Access)}
    (access : FiniteCopyAccess s) (placement : FiniteParserPlacement base s)
    (run : Replay base s events (finiteParserEntered base s)) :
    StandardParserCaller (parserTarget base) (finiteParserEntered base s) := by
  let actual := finiteParserEntered base s
  have regs := finite_parser_registers base s access
  have regions := finite_parser_regions base s access placement.room placement.upper
  have aligned := finite_parser_alignments base s access placement.stackAlign placement.upper
  have working := finite_parser_working base s access placement.room placement.upper
  have grants := finite_parser_working_grants access placement.room placement.upper run placement.workingRead placement.workingWrite
  have scopeSep : ∀ p, (scope (parserTarget base) actual).shared p → ¬(scope (parserTarget base) actual).exclusive p := by
    intro p shared exclusive
    change (∃ i : Image, (imageRegion (parserTarget base) i).Contains p) ∨
      (constantRegion (parserTarget base)).Contains p ∨ (radixRegion (parserTarget base)).Contains p ∨
      (parserRegion (parserTarget base)).Contains p ∨ (inputRegion actual).Contains p at shared
    change (outputRegion actual).Contains p ∨ (stackRegion actual).Contains p at exclusive
    rcases exclusive with out | stk
    · have inWork := working.2.2.1 p out
      rcases shared with ⟨i, hit⟩ | hit | hit | hit | hit
      · exact placement.imageApart i p hit inWork
      · exact placement.constantApart p hit inWork
      · exact placement.radixApart p hit inWork
      · exact placement.parserApart p hit inWork
      · exact regions.2.2.2.2.1 p ⟨out, hit⟩
    · have inWork := working.2.2.2 p stk
      rcases shared with ⟨i, hit⟩ | hit | hit | hit | hit
      · exact placement.imageApart i p hit inWork
      · exact placement.constantApart p hit inWork
      · exact placement.radixApart p hit inWork
      · exact placement.parserApart p hit inWork
      · exact regions.2.2.2.1 p ⟨stk, hit⟩
  have stackRadix : (stackRegion actual).Disjoint (radixRegion (parserTarget base)) := by
    intro p hit
    exact placement.radixApart p hit.2 (working.2.2.2 p hit.1)
  have inv : actual.mem.read64 ((constantRegion (parserTarget base)).base + 48#64) =
      s.mem.read64 ((constantRegion (parserTarget base)).base + 48#64) := by
    apply run.readonly_word
    intro i
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact placement.constantReadonly (48 + i.val) (by have := i.isLt; omega)
  exact {
    pc := regs.2.2.2.2
    image := fun i => (run.keeps_executable_image (placement.image i) (placement.executable i)).1
    imageValid := placement.imageValid
    executable := fun i => run.keeps_exec _ _ (placement.executable i)
    codeAlign := placement.codeAlign
    multiplyAlign := placement.multiplyAlign
    stackAlign := aligned.1
    returnAlign := by rw [regs.2.2.2.1]; exact placement.returnAlign
    radixAlign := placement.radixAlign
    inputAlign := aligned.2.1
    parserAlign := placement.parserAlign
    outputAlign := aligned.2.2
    constantAlign := placement.constantAlign
    stackRoom := by rw [regs.2.2.1]; exact placement.room
    stackValid := regions.2.2.1
    inputValid := regions.1
    radixValid := placement.radixValid
    outputValid := regions.2.1
    parserValid := placement.parserValid
    constantValid := placement.constantValid
    stackInput := regions.2.2.2.1
    outputInput := regions.2.2.2.2.1
    stackRadix := stackRadix
    stackOutput := regions.2.2.2.2.2
    scopeSeparated := scopeSep
    readInput := grants.1
    readRadix := fun p hit => run.keeps_read p 1 (placement.radixRead p hit)
    readConstants := fun p hit => run.keeps_read p 1 (placement.constantRead p hit)
    readParser := fun p hit => run.keeps_read p 1 (placement.parserRead p hit)
    readStack := grants.2.1
    writeStack := grants.2.2.1
    writeOutput := grants.2.2.2
    radix := (congrArg (·.value) (run.readonly_limbs _ placement.radixReadonly)).trans placement.radix
    parser := (run.readonly_limbs _ placement.parserReadonly).trans placement.parser
    constants := (run.readonly_limbs _ (fun i hi => placement.constantReadonly i (by omega))).trans placement.constants
    inverse := inv.trans placement.inverse }

end Crypto.BlsG1Uncompress.RISCV64
