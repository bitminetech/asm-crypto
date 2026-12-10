import Proofs.BlsG1Uncompress.X86CallerGrants
import Proofs.BlsG1Uncompress.X86ProfileParserCall
import Proofs.BlsG1Uncompress.X86ADXParserEntries

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

def parserWrapperImage (fast : Bool) : CompleteImage fast :=
  .inl (.inr (.inr (match fast with | false => .inr .wrapper | true => .inr .wrapper)))

def parserProductImage (fast : Bool) : CompleteImage fast :=
  .inl (.inr (.inr (match fast with | false => .inr .callee | true => .inr .callee)))

theorem parser_stage_geometry {s t : Cpu} (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) :
    Region.mk (t.regs.get .rsp + 144#64) 48 = regionSlice (callerFrame s) 1248 48 ∧
    Region.mk (t.regs.get .rsp) 48 = regionSlice (callerFrame s) 1104 48 ∧
    Region.mk (t.regs.get .rsp - 176#64) 176 = regionSlice (callerFrame s) 928 176 ∧
    Region.mk (t.regs.get .rsp - 176#64) 168 = regionSlice (callerFrame s) 928 168 := by
  simp only [stack, regionSlice]
  constructor
  · congr 1; bv_omega
  constructor
  · congr 1; bv_omega
  constructor <;> (congr 1; bv_omega)

theorem parser_stage_align {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority}
    (resources : CallerResources fast base rights s)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64) :
    (t.regs.get .rsp - 8#64).toNat % 16 = 8 ∧
    (t.regs.get .rsp + 144#64).toNat % 8 = 0 ∧
    (t.regs.get .rsp).toNat % 8 = 0 := by
  have n := resources.stackAligned
  have lower := resources.stackAvailable
  have upper := (s.regs.get .rsp).isLt
  rw [stack, show s.regs.get .rsp - 264#64 - 8#64 = s.regs.get .rsp - 272#64 by bv_omega,
    show s.regs.get .rsp - 264#64 + 144#64 = s.regs.get .rsp - 120#64 by bv_omega]
  have sub (k : BitVec 64) (small : k.toNat ≤ 1368) :
      (s.regs.get .rsp - k).toNat = (s.regs.get .rsp).toNat - k.toNat :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  rw [sub 272#64 (by decide), sub 120#64 (by decide), sub 264#64 (by decide)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem native_limbs (m : Mem) (p : Val) :
    Crypto.BlsFpMul.X86_64.readLimbs m p = readWords (byteView m) p := by
  simp only [Crypto.BlsFpMul.X86_64.readLimbs, readWords, byteView_read64]
  rfl

theorem caller_image_kept {fast : Bool} {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t)
    (i : CompleteImage fast) :
    loaded ((completeFamily fast base).bytes i) ((completeFamily fast base).address i) t :=
  let code := caller_code_authority resources i
  path.keeps_code ⟨code.code, code.separate⟩ (resources.image.code i)

section
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpFromBytes (radixSquared)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

def standardCallerParser {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources false base rights s)
    (stackEq : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (pc : t.rip = base + 0x17e#64) (live : t.ms = none)
    (path : LinkedReplay (completeFamily false base) (callerAuthority false base s rights) s events
      (standardParserEntryState t)) :
    StandardParserEntry (standardParseAt base) := by
  let i := parserWrapperImage false
  let m := parserProductImage false
  have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.Standard.x86Instructions := by decide +kernel
  have atTarget := ((caller_code_authority resources i).code 0 nonempty).1
  change canonical (standardParseAt base + 0#64) = true at atTarget
  have target : canonical (standardParseAt base) = true := by simpa only [BitVec.add_zero] using atTarget
  have resume : canonical (base + 0x18f#64) = true := caller_wrapper_target resources 0x18f (by decide +kernel)
  have effect := standard_parser_entry_effect t pc live target
  let out := standardParserEntryState t
  let callee := standardParseAt base
  have regions := standard_parser_entry_regions t pc live target
  have inputEq := regions.1
  have outputEq := regions.2.1
  have wideEq := regions.2.2.1
  have ownEq := regions.2.2.2.1
  have slices := parser_stage_geometry stackEq
  have inputSlice := slices.1
  have outputSlice := slices.2.1
  have wideSlice := slices.2.2.1
  have ownSlice := slices.2.2.2
  rw [inputSlice] at inputEq
  rw [outputSlice] at outputEq
  rw [wideSlice] at wideEq
  rw [ownSlice] at ownEq
  have aligned := parser_stage_align resources stackEq
  have alignStack := aligned.1
  have alignInput := aligned.2.1
  have alignOutput := aligned.2.2
  have valid := caller_frame_valid resources
  have codeMem := caller_image_kept resources path i
  have mulMem := caller_image_kept resources path m
  refine {
    cpu := out
    authority := callerAuthority false base s rights
    pc := effect.1
    live := effect.2.2.2.2.2.2.2.2
    code := codeMem
    multiplyImage := mulMem
    stackAlign := ?_
    radixAlign := resources.image.literalAligned .parserRadix
    inputAlign := ?_
    parserAlign := resources.image.literalAligned .parserCompare
    outputAlign := ?_
    constantsAlign := resources.image.literalAligned .parserModulus
    stackValid := wideEq.symm ▸ regionSlice_valid _ 928 176 valid (by change _ ≤ 1368; decide)
    codeValid := resources.image.codeValid i
    calleeValid := resources.image.codeValid m
    inputValid := inputEq.symm ▸ regionSlice_valid _ 1248 48 valid (by change _ ≤ 1368; decide)
    radixValid := resources.image.literalValid .parserRadix
    outputValid := outputEq.symm ▸ regionSlice_valid _ 1104 48 valid (by change _ ≤ 1368; decide)
    parserValid := resources.image.literalValid .parserCompare
    constantsValid := resources.image.literalValid .parserModulus
    stackInput := ?_
    outputInput := ?_
    stackRadix := ?_
    stackOutput := ?_
    stackParser := ?_
    stackConstants := ?_
    stackCode := ?_
    stackCallee := ?_
    outputCode := ?_
    outputCallee := ?_
    outputParser := ?_
    outputConstants := ?_
    codeRights := ?_
    calleeRights := ?_
    outputRadix := ?_
    readInput := ?_
    readRadix := caller_literal_read resources .parserRadix
    readConstants := caller_literal_read resources .parserModulus
    readParser := caller_literal_read resources .parserCompare
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    returnCanonical := ?_
    radixImage := ?_
    parserImage := ?_
    modulusImage := ?_
    inverseImage := ?_
  }
  · change (out.regs.get .rsp).toNat % 16 = 8; rw [effect.2.2.2.1]; exact alignStack
  · change (out.regs.get .rdi).toNat % 8 = 0; rw [effect.2.1]; exact alignInput
  · change (out.regs.get .rsi).toNat % 8 = 0; rw [effect.2.2.1]; exact alignOutput
  · rw [wideEq, inputEq]; exact regionSlices_disjoint _ 928 176 1248 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [outputEq, inputEq]; exact regionSlices_disjoint _ 1104 48 1248 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserRadix
  · rw [wideEq, outputEq]; exact regionSlices_disjoint _ 928 176 1104 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserCompare
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserModulus
  · rw [wideEq]; exact caller_code_disjoint resources 928 176 (by decide) i
  · rw [wideEq]; exact caller_code_disjoint resources 928 176 (by decide) m
  · rw [outputEq]; exact caller_code_disjoint resources 1104 48 (by decide) i
  · rw [outputEq]; exact caller_code_disjoint resources 1104 48 (by decide) m
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserCompare
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserModulus
  · intro p hit
    have held : linkedCode false base p := ⟨i, hit⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl held)))), resources.executeCode p held, held⟩
  · intro p hit
    have held : linkedCode false base p := ⟨m, hit⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl held)))), resources.executeCode p held, held⟩
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserRadix
  · intro p hit; rw [inputEq] at hit
    exact caller_read resources p (Or.inr (caller_slice resources 1248 48 (by decide) p hit))
  · intro p hit; rw [wideEq] at hit
    exact caller_read resources p (Or.inr (caller_slice resources 928 176 (by decide) p hit))
  · intro p hit; rw [ownEq] at hit
    exact caller_write resources p (caller_slice resources 928 168 (by decide) p hit)
  · intro p hit; rw [outputEq] at hit
    exact caller_write resources p (caller_slice resources 1104 48 (by decide) p hit)
  · change canonical (out.mem.readSize .q (out.regs.get .rsp)) = true
    rw [effect.2.2.2.2.2.2.2.1, effect.2.2.2.1, Crypto.X86_64.read64_write64]
    exact resume
  · rw [native_limbs, show (radixRegion callee).base = (linkedLiteral false base .parserRadix).base by rfl,
      caller_literal_words resources path .parserRadix (by change 48 ≤ 48; decide)]
    decide +kernel
  · rw [native_limbs, show (parserRegion callee).base = (linkedLiteral false base .parserCompare).base by rfl,
      caller_literal_words resources path .parserCompare (by change 48 ≤ 48; decide)]
    rfl
  · have w := caller_literal_words resources path .parserModulus (by change 48 ≤ 56; decide)
    change readWords (byteView out.mem)
      (Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyBase callee)) = modulusWords at w
    unfold Crypto.BlsFpMul.X86_64.StandardCall.modulusWords
    simpa only [readWords, ← byteView_read64] using w
  · unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change out.mem.readSize .q ((linkedLiteral false base .parserModulus).base + 48#64) = _
    exact (caller_literal_word resources path .parserModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (resources.image.inverse .parserModulus (by simp))

end

section
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpFromBytes (radixSquared)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

def adxCallerParser {base : Val} {s t : Cpu} {rights : Authority} {events}
    (resources : CallerResources true base rights s)
    (stackEq : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (pc : t.rip = base + 0x17e#64) (live : t.ms = none)
    (path : LinkedReplay (completeFamily true base) (callerAuthority true base s rights) s events
      (adxParserEntryState t)) :
    ADXParserEntry (adxParseAt base) := by
  let i := parserWrapperImage true
  let m := parserProductImage true
  have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.StandardAccelerated.x86Instructions := by decide +kernel
  have atTarget := ((caller_code_authority resources i).code 0 nonempty).1
  change canonical (adxParseAt base + 0#64) = true at atTarget
  have target : canonical (adxParseAt base) = true := by simpa only [BitVec.add_zero] using atTarget
  have resume : canonical (base + 0x18f#64) = true := caller_wrapper_target resources 0x18f (by decide +kernel)
  have effect := adx_parser_entry_effect t pc live target
  let out := adxParserEntryState t
  let callee := adxParseAt base
  have regions := adx_parser_entry_regions t pc live target
  have inputEq := regions.1
  have outputEq := regions.2.1
  have wideEq := regions.2.2.1
  have ownEq := regions.2.2.2.1
  have slices := parser_stage_geometry stackEq
  have inputSlice := slices.1
  have outputSlice := slices.2.1
  have wideSlice := slices.2.2.1
  have ownSlice := slices.2.2.2
  rw [inputSlice] at inputEq
  rw [outputSlice] at outputEq
  rw [wideSlice] at wideEq
  rw [ownSlice] at ownEq
  have aligned := parser_stage_align resources stackEq
  have alignStack := aligned.1
  have alignInput := aligned.2.1
  have alignOutput := aligned.2.2
  have valid := caller_frame_valid resources
  have codeMem := caller_image_kept resources path i
  have mulMem := caller_image_kept resources path m
  refine {
    cpu := out
    authority := callerAuthority true base s rights
    pc := effect.1
    live := effect.2.2.2.2.2.2.2.2
    code := codeMem
    multiplyImage := mulMem
    stackAlign := ?_
    radixAlign := resources.image.literalAligned .parserRadix
    inputAlign := ?_
    parserAlign := resources.image.literalAligned .parserCompare
    outputAlign := ?_
    constantsAlign := resources.image.literalAligned .parserModulus
    stackValid := wideEq.symm ▸ regionSlice_valid _ 928 176 valid (by change _ ≤ 1368; decide)
    codeValid := resources.image.codeValid i
    calleeValid := resources.image.codeValid m
    inputValid := inputEq.symm ▸ regionSlice_valid _ 1248 48 valid (by change _ ≤ 1368; decide)
    radixValid := resources.image.literalValid .parserRadix
    outputValid := outputEq.symm ▸ regionSlice_valid _ 1104 48 valid (by change _ ≤ 1368; decide)
    parserValid := resources.image.literalValid .parserCompare
    constantsValid := resources.image.literalValid .parserModulus
    stackInput := ?_
    outputInput := ?_
    stackRadix := ?_
    stackOutput := ?_
    stackParser := ?_
    stackConstants := ?_
    stackCode := ?_
    stackCallee := ?_
    outputCode := ?_
    outputCallee := ?_
    outputParser := ?_
    outputConstants := ?_
    codeRights := ?_
    calleeRights := ?_
    outputRadix := ?_
    readInput := ?_
    readRadix := caller_literal_read resources .parserRadix
    readConstants := caller_literal_read resources .parserModulus
    readParser := caller_literal_read resources .parserCompare
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    returnCanonical := ?_
    radixImage := ?_
    parserImage := ?_
    modulusImage := ?_
    inverseImage := ?_
  }
  · change (out.regs.get .rsp).toNat % 16 = 8; rw [effect.2.2.2.1]; exact alignStack
  · change (out.regs.get .rdi).toNat % 8 = 0; rw [effect.2.1]; exact alignInput
  · change (out.regs.get .rsi).toNat % 8 = 0; rw [effect.2.2.1]; exact alignOutput
  · rw [wideEq, inputEq]; exact regionSlices_disjoint _ 928 176 1248 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [outputEq, inputEq]; exact regionSlices_disjoint _ 1104 48 1248 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserRadix
  · rw [wideEq, outputEq]; exact regionSlices_disjoint _ 928 176 1104 48 valid (by decide) (by change _ ≤ 1368; decide)
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserCompare
  · rw [wideEq]; exact caller_literal_disjoint resources 928 176 (by decide) .parserModulus
  · rw [wideEq]; exact caller_code_disjoint resources 928 176 (by decide) i
  · rw [wideEq]; exact caller_code_disjoint resources 928 176 (by decide) m
  · rw [outputEq]; exact caller_code_disjoint resources 1104 48 (by decide) i
  · rw [outputEq]; exact caller_code_disjoint resources 1104 48 (by decide) m
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserCompare
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserModulus
  · intro p hit
    have held : linkedCode true base p := ⟨i, hit⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl held)))), resources.executeCode p held, held⟩
  · intro p hit
    have held : linkedCode true base p := ⟨m, hit⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl held)))), resources.executeCode p held, held⟩
  · rw [outputEq]; exact caller_literal_disjoint resources 1104 48 (by decide) .parserRadix
  · intro p hit; rw [inputEq] at hit
    exact caller_read resources p (Or.inr (caller_slice resources 1248 48 (by decide) p hit))
  · intro p hit; rw [wideEq] at hit
    exact caller_read resources p (Or.inr (caller_slice resources 928 176 (by decide) p hit))
  · intro p hit; rw [ownEq] at hit
    exact caller_write resources p (caller_slice resources 928 168 (by decide) p hit)
  · intro p hit; rw [outputEq] at hit
    exact caller_write resources p (caller_slice resources 1104 48 (by decide) p hit)
  · change canonical (out.mem.readSize .q (out.regs.get .rsp)) = true
    rw [effect.2.2.2.2.2.2.2.1, effect.2.2.2.1, Crypto.X86_64.read64_write64]
    exact resume
  · rw [native_limbs, show (radixRegion callee).base = (linkedLiteral true base .parserRadix).base by rfl,
      caller_literal_words resources path .parserRadix (by change 48 ≤ 48; decide)]
    decide +kernel
  · rw [native_limbs, show (parserRegion callee).base = (linkedLiteral true base .parserCompare).base by rfl,
      caller_literal_words resources path .parserCompare (by change 48 ≤ 48; decide)]
    rfl
  · have w := caller_literal_words resources path .parserModulus (by change 48 ≤ 56; decide)
    change readWords (byteView out.mem)
      (Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyBase callee)) = modulusWords at w
    unfold Crypto.BlsFpMul.X86_64.ADX.modulusWords
    simpa only [readWords, ← byteView_read64] using w
  · unfold Crypto.BlsFpMul.X86_64.ADX.constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change out.mem.readSize .q ((linkedLiteral true base .parserModulus).base + 48#64) = _
    exact (caller_literal_word resources path .parserModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (resources.image.inverse .parserModulus (by simp))

end

end Crypto.BlsG1Uncompress.X86_64
