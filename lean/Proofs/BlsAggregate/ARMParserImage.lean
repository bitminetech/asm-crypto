import Proofs.BlsAggregate.ARMSpace
import Proofs.BlsG2Uncompress.ARMLocalMemory

set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsG2Uncompress.ARM64 (ImageInvocation literalArea codeArea ImageLiterals frame scope)
open EthLib.Cryptography.Bls (G2 BLSSignature)

def parserShared (base x : Address) :=
  (∃ i, (codeArea base i).Contains x) ∨ (∃ k, (literalArea base k).Contains x)

structure ParserImage (base : Address) (o : State) : Prop where
  alignedEntry : base.toNat % 4 = 0
  alignedLink : (o.pc + 200#64).toNat % 4 = 0
  codeValid : ∀ i, (codeArea base i).Valid
  literalValid : ∀ k, (literalArea base k).Valid
  literalAligned : ∀ k, (literalArea base k).base.toNat % 8 = 0
  loaded : ∀ i, (BlsG2Uncompress.ARM64.imageAt base i).CodeLoaded o.mem
  apart : ∀ p, (layoutAt o).area.Contains p → ¬parserShared base p
  literalRead : ∀ k p, (literalArea base k).Contains p → o.mem.canRead p 1 = true
  literals : ImageLiterals base o.mem

theorem ParserImage.transport {base : Address} {s t : State}
    (resources : ParserImage base s)
    (same : ∀ kind p, (literalArea base kind).Contains p → t.mem.cells p = s.mem.cells p) :
    ImageLiterals base t.mem := by
  constructor
  · intro kind
    have width : 48 ≤ (BlsG2Uncompress.ARM64.literalArea base kind).bytes := by
      cases kind <;> try exact of_decide_eq_true rfl
      rename_i op
      cases op <;> exact of_decide_eq_true rfl
    rw [BlsG2Uncompress.ARM64.words_of_same_cells _ (resources.literalValid kind) width (same kind)]
    exact resources.literals.words kind
  · let area := BlsG2Uncompress.ARM64.literalArea base .twist
    have transported := BlsG2Uncompress.ARM64.words_of_same_cells (regionSlice area 48 48)
      (regionSlice_valid _ _ _ (resources.literalValid .twist) (by change 48 + 48 ≤ 96; decide)) (by change 48 ≤ 48; decide)
      (fun p hit => same .twist p
        (regionSlice_inside _ 48 48 (resources.literalValid .twist) (by change 48 + 48 ≤ 96; decide) p hit))
    exact transported.trans resources.literals.upperTwist
  · have transported :
        BlsFp2Mul.ARM64.readWords t.mem
          (BlsG2Uncompress.ARM64.literalArea base .modulusSquared).base 12 =
        BlsFp2Mul.ARM64.readWords s.mem
          (BlsG2Uncompress.ARM64.literalArea base .modulusSquared).base 12 := by
      unfold BlsFp2Mul.ARM64.readWords
      apply List.map_congr_left
      intro i hi
      have bound := List.mem_range.mp hi
      exact BlsG2Uncompress.ARM64.word_of_same_cells _ (resources.literalValid .modulusSquared)
        (8 * i) (by change 8 * i + 8 ≤ 96; omega) (same .modulusSquared)
    exact transported.trans resources.literals.squared
  · intro kind member
    have fits : 48 + 8 ≤ (BlsG2Uncompress.ARM64.literalArea base kind).bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    rw [BlsG2Uncompress.ARM64.word_of_same_cells _ (resources.literalValid kind) 48 fits (same kind)]
    exact resources.literals.inverse kind member

theorem Access.parse {o s : State} {i : Nat} {k : BLSSignature} {p : G2} (a : Access o)
    (img : ParserImage (parseBase o.pc) o) (run : Reached o s)
    (lt : i < (header o).count) (r : Parsing o i k p s) :
    ∃ c : ImageInvocation (parseBase o.pc), c.cpu = s := by
  have g := a.placed.good
  have child (x) (hit : (frame s).Contains x) : (layoutAt o).callee.Contains x := by
    rw [frame,r.regs.stack] at hit
    exact g.localStack 1824 (by change 1824 ≤ 2592;decide) _ hit
  have onStack (x) (hit : (scope (parseBase o.pc) s).exclusive x) : (layoutAt o).area.Contains x := by
    rcases hit with h|h
    · rw [r.dest] at h
      exact a.inside _ (g.point_inside _ h)
    · exact g.child_inside _ (child _ h)
  obtain ⟨_,walk⟩ := id run
  refine ⟨{
    cpu := s, atEntry := r.entry, live := r.live, alignedPC := img.alignedEntry
    alignedSP := a.stack r.regs.stack, alignedReturn := by rw [r.link];exact img.alignedLink
    alignedInput := by rw [r.source];exact a.placed.input.aligned _
    alignedOutput := by rw [r.dest];exact a.point
    stackAvailable := by rw [r.regs.stack];exact Nat.le_trans (by change 1824 ≤ 2592;decide) g.child_room
    inputValid := by rw [r.source];exact a.placed.input.slot_valid _ lt
    outputValid := by rw [r.dest];exact a.pointValid
    validCode := img.codeValid, validLiteral := img.literalValid, alignedLiteral := img.literalAligned
    stackOutput := ?_, separated := ?_, loaded := fun j => walk.keeps_code (img.loaded j)
    readInput := ?_, writeOutput := fun x hit => run.write (a.stackWrite x (onStack x (.inl hit)))
    readFrame := fun x hit => run.read (a.stackRead x (g.child_inside x (child _ hit)))
    writeFrame := fun x hit => run.write (a.stackWrite x (g.child_inside x (child _ hit)))
    readLiteral := fun j x hit => run.read (img.literalRead j x hit)
    literals := img.transport (t := s) fun j x hit =>
      a.unchanged r.acc.stable x (fun h => img.apart _ h (.inr ⟨j,hit⟩))
  },rfl⟩
  · rw [r.dest]
    exact fun x h => g.callee_workspace x ⟨child x h.1,g.point_inside x h.2⟩
  · intro x ex sh
    rcases sh with input|other
    · rw [r.source] at input
      exact a.placed.listStack x ⟨a.placed.input.slot_inside _ lt _ input,onStack x ex⟩
    · exact img.apart x (onStack x ex) other
  · intro x hit
    rw [r.source] at hit
    exact run.read (a.inputRead x (a.placed.input.slot_inside _ lt _ hit))

#print axioms ParserImage.transport
#print axioms Access.parse

end Crypto.BlsAggregate.ARM64
