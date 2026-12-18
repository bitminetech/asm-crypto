import Proofs.BlsG2Decode.ARMParserLaunch
import Proofs.BlsG2Uncompress.ARMLocalMemory
import Proofs.BlsG2Uncompress.ARMImageLiterals

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

abbrev ParserInvocation := BlsG2Uncompress.ARM64.ImageInvocation

structure ParserResources (base : Address) (s : State) : Prop extends CaptureResources s where
  alignedEntry : (parserBase base).toNat % 4 = 0
  alignedLink : (base + 48#64).toNat % 4 = 0
  alignedInput : (parserInput s).base.toNat % 8 = 0
  codeValid : ∀ i, (BlsG2Uncompress.ARM64.codeArea (parserBase base) i).Valid
  literalValid : ∀ k, (BlsG2Uncompress.ARM64.literalArea (parserBase base) k).Valid
  literalAligned : ∀ k, (BlsG2Uncompress.ARM64.literalArea (parserBase base) k).base.toNat % 8 = 0
  loaded : ∀ i, (imageAt base (.parser i)).CodeLoaded s.mem
  stackCode : ∀ i, (stack s).Disjoint (BlsG2Uncompress.ARM64.codeArea (parserBase base) i)
  stackLiteral : ∀ k, (stack s).Disjoint (BlsG2Uncompress.ARM64.literalArea (parserBase base) k)
  inputRead : ∀ p, (parserInput s).Contains p → s.mem.canRead p 1 = true
  stackRead : ∀ p, (stack s).Contains p → s.mem.canRead p 1 = true
  literalRead : ∀ k p, (BlsG2Uncompress.ARM64.literalArea (parserBase base) k).Contains p →
    s.mem.canRead p 1 = true
  literals : BlsG2Uncompress.ARM64.ImageLiterals (parserBase base) s.mem

theorem literals_transport {base : Address} {s t : State}
    (resources : ParserResources base s)
    (frame : ∀ p, ¬ (savedSlot s).Contains p → t.mem.cells p = s.mem.cells p) :
    BlsG2Uncompress.ARM64.ImageLiterals (parserBase base) t.mem := by
  have valid := stack_valid resources.stackAvailable
  have same (kind : BlsG2Uncompress.ARM64.Literal) (p : Address)
      (hit : (BlsG2Uncompress.ARM64.literalArea (parserBase base) kind).Contains p) :
      t.mem.cells p = s.mem.cells p := by
    apply frame
    intro saved
    exact resources.stackLiteral kind p
      ⟨regionSlice_inside _ _ _ valid (by change 3792 + 96 ≤ 3888; decide) p saved, hit⟩
  constructor
  · intro kind
    have width : 48 ≤ (BlsG2Uncompress.ARM64.literalArea (parserBase base) kind).bytes := by
      cases kind <;> try exact of_decide_eq_true rfl
      rename_i op
      cases op <;> exact of_decide_eq_true rfl
    rw [BlsG2Uncompress.ARM64.words_of_same_cells _ (resources.literalValid kind) width (same kind)]
    exact resources.literals.words kind
  · let area := BlsG2Uncompress.ARM64.literalArea (parserBase base) .twist
    have transported := BlsG2Uncompress.ARM64.words_of_same_cells (regionSlice area 48 48)
      (regionSlice_valid _ _ _ (resources.literalValid .twist) (by change 48 + 48 ≤ 96; decide)) (by change 48 ≤ 48; decide)
      (fun p hit => same .twist p
        (regionSlice_inside _ 48 48 (resources.literalValid .twist) (by change 48 + 48 ≤ 96; decide) p hit))
    exact transported.trans resources.literals.upperTwist
  · have transported :
        BlsFp2Mul.ARM64.readWords t.mem
          (BlsG2Uncompress.ARM64.literalArea (parserBase base) .modulusSquared).base 12 =
        BlsFp2Mul.ARM64.readWords s.mem
          (BlsG2Uncompress.ARM64.literalArea (parserBase base) .modulusSquared).base 12 := by
      unfold BlsFp2Mul.ARM64.readWords
      apply List.map_congr_left
      intro i hi
      have bound := List.mem_range.mp hi
      exact BlsG2Uncompress.ARM64.word_of_same_cells _ (resources.literalValid .modulusSquared)
        (8 * i) (by change 8 * i + 8 ≤ 96; omega) (same .modulusSquared)
    exact transported.trans resources.literals.squared
  · intro kind member
    have fits : 48 + 8 ≤ (BlsG2Uncompress.ARM64.literalArea (parserBase base) kind).bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    rw [BlsG2Uncompress.ARM64.word_of_same_cells _ (resources.literalValid kind) 48 fits (same kind)]
    exact resources.literals.inverse kind member

def parser_invocation {base : Address} {s t : State} {events}
    (resources : ParserResources base s)
    (path : LinkedExecution (imageAt base) s events t)
    (pc : t.pc = parserBase base) (link : t.readReg64 .lr = base + 48#64)
    (placed : t.sp = s.sp - 400#64) (live : t.status = .Running)
    (arg : t.readReg64 .x1 = t.sp)
    (source : t.readReg64 .x0 = s.readReg64 .x0)
    (frame : ∀ p, ¬ (savedSlot s).Contains p → t.mem.cells p = s.mem.cells p) :
    ParserInvocation (parserBase base) := by
  have valid := stack_valid resources.stackAvailable
  have framePlace := parser_stack placed
  have pointPlace := parser_output placed arg
  have avail : 1824 ≤ t.sp.toNat := by
    have room := resources.stackAvailable
    rw [placed, BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]
    change 1824 ≤ s.sp.toNat - 400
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
  have src : parserInput t = parserInput s := by simp [parserInput, BlsG2Uncompress.ARM64.input, source]
  have inFrame p (hit : (BlsG2Uncompress.ARM64.frame t).Contains p) : (stack s).Contains p := by
    rw [framePlace] at hit
    exact regionSlice_inside _ _ _ valid (by change 1664 + 1824 ≤ 3888; decide) p hit
  have inPoint p (hit : (BlsG2Uncompress.ARM64.output t).Contains p) : (stack s).Contains p := by
    rw [pointPlace] at hit
    exact regionSlice_inside _ _ _ valid (by change 3488 + 288 ≤ 3888; decide) p hit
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
  · simpa [BlsG2Uncompress.ARM64.output, arg] using av8
  · rw [pointPlace]
    exact regionSlice_valid _ _ _ valid (by change 3488 + 288 ≤ 3888; decide)
  · intro p owned shared
    have inside := owned.elim (inPoint p) (inFrame p)
    rcases shared with h | ⟨i, h⟩ | ⟨k, h⟩
    · exact resources.stackInput p ⟨inside, src ▸ h⟩
    · exact resources.stackCode i p ⟨inside, h⟩
    · exact resources.stackLiteral k p ⟨inside, h⟩

def parserEntry {base : Address} {s : State} (res : ParserResources base s)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) : ParserInvocation (parserBase base) :=
  let start := launch_parser res.toCaptureResources pc live loaded
  parser_invocation res start.path start.pc start.link start.stack start.live start.result start.source start.frame

theorem parser_admitted {base : Address} {s : State} (res : ParserResources base s)
    (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ParserStarted base s (parserEntry res pc live loaded).cpu :=
  launch_parser res.toCaptureResources pc live loaded

#print axioms literals_transport
#print axioms parser_admitted

end Crypto.BlsG2Decode.ARM64
