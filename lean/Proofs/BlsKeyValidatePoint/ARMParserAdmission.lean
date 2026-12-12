import Proofs.BlsKeyValidatePoint.ARMStack
import Proofs.BlsG1Uncompress.ARMImageLiterals

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

abbrev ParserInvocation := BlsG1Uncompress.ARM64.ImageInvocation
abbrev parserInput := BlsG1Uncompress.ARM64.input

structure ParserResources (base : Address) (s : State) : Prop where
  stackAvailable : 2640 ≤ s.sp.toNat
  alignedStack : s.spAligned = true
  alignedEntry : (parserBase base).toNat % 4 = 0
  alignedLink : (base + 48#64).toNat % 4 = 0
  alignedInput : (parserInput s).base.toNat % 8 = 0
  inputValid : (parserInput s).Valid
  codeValid : ∀ i, (BlsG1Uncompress.ARM64.codeArea (parserBase base) i).Valid
  literalValid : ∀ k, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).Valid
  literalAligned : ∀ k, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).base.toNat % 8 = 0
  loaded : ∀ i, (imageAt base (.parser i)).CodeLoaded s.mem
  stackInput : (stack s).Disjoint (parserInput s)
  stackCode : ∀ i, (stack s).Disjoint (BlsG1Uncompress.ARM64.codeArea (parserBase base) i)
  stackLiteral : ∀ k, (stack s).Disjoint (BlsG1Uncompress.ARM64.literalArea (parserBase base) k)
  inputRead : ∀ p, (parserInput s).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack s).Contains p → s.mem.canWrite p 1 = true
  literalRead : ∀ k p, (BlsG1Uncompress.ARM64.literalArea (parserBase base) k).Contains p →
    s.mem.canRead p 1 = true
  literals : BlsG1Uncompress.ARM64.ImageLiterals (parserBase base) s.mem

private theorem literals_transport {base : Address} {s t : State}
    (resources : ParserResources base s)
    (frame : ∀ p, ¬ (savedSlot s).Contains p → t.mem.cells p = s.mem.cells p) :
    BlsG1Uncompress.ARM64.ImageLiterals (parserBase base) t.mem := by
  have valid := stack_valid resources.stackAvailable
  have same (kind : BlsG1Uncompress.ARM64.Literal) (p : Address)
      (hit : (BlsG1Uncompress.ARM64.literalArea (parserBase base) kind).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    apply frame
    intro saved
    exact resources.stackLiteral kind p
      ⟨regionSlice_inside _ _ _ valid (by change 2544 + 96 ≤ 2640; decide) p saved, hit⟩
  constructor
  · intro kind
    have width : 48 ≤ (BlsG1Uncompress.ARM64.literalArea (parserBase base) kind).bytes := by
      cases kind <;> exact of_decide_eq_true rfl
    rw [BlsG1Uncompress.ARM64.words_of_same_cells _ (resources.literalValid kind) width (same kind)]
    exact resources.literals.words kind
  · intro kind member
    have fits : 48 + 8 ≤ (BlsG1Uncompress.ARM64.literalArea (parserBase base) kind).bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    rw [BlsG1Uncompress.ARM64.word_of_same_cells _ (resources.literalValid kind) 48 fits (same kind)]
    exact resources.literals.inverse kind member

def parser_invocation {base : Address} {s t : State} {events}
    (resources : ParserResources base s)
    (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = parserBase base) (link : t.readReg64 .lr = base + 48#64)
    (placed : t.sp = s.sp - 256#64) (live : t.status = .Running)
    (arg : t.readReg64 .x1 = t.sp)
    (source : t.readReg64 .x0 = s.readReg64 .x0)
    (frame : ∀ p, ¬ (savedSlot s).Contains p → t.mem.cells p = s.mem.cells p) :
    ParserInvocation (parserBase base) := by
  have valid := stack_valid resources.stackAvailable
  have framePlace := parser_stack placed
  have pointPlace := parser_output placed arg
  have avail : 1440 ≤ t.sp.toNat := by
    have room := resources.stackAvailable
    rw [placed, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    change 1440 ≤ s.sp.toNat - 256
    omega
  have av16 : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [placed, BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp resources.alignedStack) (by decide)]
    rfl
  have av8 : t.sp.toNat % 8 = 0 := by
    have alignment := congrArg BitVec.toNat (beq_iff_eq.mp av16)
    change (t.sp.toNat &&& (2^4 - 1)) = 0 at alignment
    rw [Nat.and_two_pow_sub_one_eq_mod] at alignment
    omega
  have src : parserInput t = parserInput s := by simp [parserInput, BlsG1Uncompress.ARM64.input, source]
  have inFrame p (hit : (BlsG1Uncompress.ARM64.frame t).Contains p) : (stack s).Contains p := by
    rw [framePlace] at hit
    exact regionSlice_inside _ _ _ valid (by change 944 + 1440 ≤ 2640; decide) p hit
  have inPoint p (hit : (BlsG1Uncompress.ARM64.output t).Contains p) : (stack s).Contains p := by
    rw [pointPlace] at hit
    exact regionSlice_inside _ _ _ valid (by change 2384 + 144 ≤ 2640; decide) p hit
  refine {
    cpu := t, atEntry := pc, live := live, alignedPC := resources.alignedEntry
    alignedSP := av16, alignedReturn := by rw [link]; exact resources.alignedLink
    alignedInput := by change (parserInput t).base.toNat % 8 = 0; rw [src]; exact resources.alignedInput, alignedOutput := ?_, stackAvailable := avail
    inputValid := by change (parserInput t).Valid; rw [src]; exact resources.inputValid, outputValid := ?_
    validCode := resources.codeValid, validLiteral := resources.literalValid
    alignedLiteral := resources.literalAligned, stackOutput := parser_disjoint valid placed arg
    separated := ?_, loaded := fun i => path.keeps_code (resources.loaded i)
    readInput := fun p hit => keeps_read path _ _ (resources.inputRead p (src ▸ hit))
    writeOutput := fun p hit => keeps_write path _ _ (resources.stackWrite p (inPoint p hit))
    readFrame := fun p hit => keeps_read path _ _ (resources.stackRead p (inFrame p hit))
    writeFrame := fun p hit => keeps_write path _ _ (resources.stackWrite p (inFrame p hit))
    readLiteral := fun k p hit => keeps_read path _ _ (resources.literalRead k p hit)
    literals := literals_transport resources frame
  }
  · simpa [BlsG1Uncompress.ARM64.output, arg] using av8
  · rw [pointPlace]
    exact regionSlice_valid _ _ _ valid (by change 2384 + 144 ≤ 2640; decide)
  · intro p owned shared
    have inside := owned.elim (inPoint p) (inFrame p)
    rcases shared with h | ⟨i, h⟩ | ⟨k, h⟩
    · exact resources.stackInput p ⟨inside, src ▸ h⟩
    · exact resources.stackCode i p ⟨inside, h⟩
    · exact resources.stackLiteral k p ⟨inside, h⟩

end Crypto.BlsKeyValidatePoint.ARM64
