import Proofs.BlsAggregate.ARMSpace
import Proofs.BlsG2Uncompress.ARMLocalMemory

set_option maxRecDepth 25000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.BlsG2Uncompress.ARM64 (word_of_same_cells words_of_same_cells)
open Crypto.BlsG2Compress.ARM64 (scope input frame codeMember poolMember Caller AffineConstants
  squaredArea exponentArea oneArea modulusArea signConstantArea)
open EthLib.Cryptography.Bls (G2)

def compressionShared (base x : Address) := codeMember base x ∨ poolMember base x

structure CompressionImage (base : Address) (o : State) : Prop where
  alignedEntry : base.toNat % 4 = 0
  alignedLink : (o.pc + 256#64).toNat % 4 = 0
  validCode : ∀ i, (BlsG2Compress.ARM64.Image.area base i).Valid
  loaded : ∀ i, (BlsG2Compress.ARM64.imageAt base i).CodeLoaded o.mem
  apart : ∀ p, (layoutAt o).area.Contains p ∨ (output o).Contains p → ¬compressionShared base p
  poolRead : ∀ p, poolMember base p → o.mem.canRead p 1 = true
  constants : AffineConstants base o

theorem affine_transport {base : Address} {o s : State} (c : AffineConstants base o)
    (stable : ∀ p, poolMember base p → s.mem.cells p = o.mem.cells p) :
    AffineConstants base s := by
  have exponent := words_of_same_cells _ c.exponentValid (by exact of_decide_eq_true rfl)
    (fun x h => stable x (.inl (.inl (.inl (.inl h)))))
  have one := words_of_same_cells _ c.oneValid (by exact of_decide_eq_true rfl)
    (fun x h => stable x (.inl (.inl (.inl (.inr (.inl h))))))
  have modulus x (h : (modulusArea base).Contains x) :=
    stable x (.inl (.inl (.inl (.inr (.inr h)))))
  have mul x (h : (Crypto.BlsG2Affine.ARM64.mulPool (BlsG2Compress.ARM64.Callee.affine.base base)).Contains x) :=
    stable x (.inl (.inr (.inr (.inl h))))
  have sign x (h : (signConstantArea base).Contains x) := stable x (.inr (.inr (.inr h)))
  refine {
    squaredValid := c.squaredValid, squaredValue := ?_
    exponentValid := c.exponentValid, exponentAligned := c.exponentAligned, oneValid := c.oneValid
    modulusValid := c.modulusValid, modulusAligned := c.modulusAligned
    exponentValue := by rw [exponent];exact c.exponentValue
    oneValue := by rw [one];exact c.oneValue
    modulusValue := (words_of_same_cells _ c.modulusValid (by exact of_decide_eq_true rfl) modulus).trans c.modulusValue
    inverseValue := (word_of_same_cells _ c.modulusValid 48 (by exact of_decide_eq_true rfl) modulus).trans c.inverseValue
    mulPoolValid := c.mulPoolValid, inverseAddValid := c.inverseAddValid, inverseNegateValid := c.inverseNegateValid
    squarePoolValid := c.squarePoolValid
    mulPoolValue := (words_of_same_cells _ c.mulPoolValid (by exact of_decide_eq_true rfl) mul).trans c.mulPoolValue
    mulPoolInverse := (word_of_same_cells _ c.mulPoolValid 48 (by exact of_decide_eq_true rfl) mul).trans c.mulPoolInverse
    inverseAddValue := ?_, inverseNegateValue := ?_, squarePoolValue := ?_
    signPoolValid := c.signPoolValid, signPoolAligned := c.signPoolAligned
    signPoolValue := (words_of_same_cells _ c.signPoolValid (by exact of_decide_eq_true rfl) sign).trans c.signPoolValue
    signPoolInverse := (word_of_same_cells _ c.signPoolValid 48 (by exact of_decide_eq_true rfl) sign).trans c.signPoolInverse }
  · have words : BlsFp2Mul.ARM64.readWords s.mem (squaredArea base).base 12 =
        BlsFp2Mul.ARM64.readWords o.mem (squaredArea base).base 12 := by
      unfold BlsFp2Mul.ARM64.readWords
      apply List.map_congr_left
      intro i hi
      have bound := List.mem_range.mp hi
      exact word_of_same_cells _ c.squaredValid (8 * i) (by change 8 * i+8 ≤ 96;omega)
        (fun x h => stable x (.inl (.inr (.inl h))))
    rw [words];exact c.squaredValue
  · exact (words_of_same_cells _ c.inverseAddValid (by exact of_decide_eq_true rfl)
      (fun x h => stable x (.inl (.inl (.inr (.inl h)))))).trans c.inverseAddValue
  · exact (words_of_same_cells _ c.inverseNegateValid (by exact of_decide_eq_true rfl)
      (fun x h => stable x (.inl (.inl (.inr (.inr h)))))).trans c.inverseNegateValue
  · intro op
    exact (words_of_same_cells _ (c.squarePoolValid op) (by cases op <;> exact of_decide_eq_true rfl)
      (fun x h => stable x (.inl (.inr (.inr (.inr ⟨op,h⟩)))))).trans (c.squarePoolValue op)

theorem Access.encoding {o s : State} {p : G2} (a : Access o)
    (img : CompressionImage (compressBase o.pc) o) (run : Reached o s) (r : Encoding o p s) :
    ∃ c : Caller (compressBase o.pc), c.cpu = s := by
  have g := a.placed.good
  let first := side (header o).count
  have src : input s = (layoutAt o).buffer first := by
    rw [input,r.source,Stack.buffer_eq]
  have child x (hit : (frame s).Contains x) : (layoutAt o).callee.Contains x := by
    rw [frame,r.stack] at hit
    exact g.localStack 1856 (by change 1856 ≤ 2592;decide) x hit
  have srcIn x (hit : (input s).Contains x) : (layoutAt o).workspace.Contains x :=
    g.buffer_inside first x (by rw [← src];exact hit)
  have avoid x (h : (scope (compressBase o.pc) s).exclusive x) : ¬compressionShared (compressBase o.pc) x := by
    apply img.apart
    rcases h with dst|aux
    · rw [r.dest] at dst;exact .inr dst
    · exact .inl (g.child_inside x (child x aux))
  obtain ⟨_,path⟩ := id run
  refine ⟨{
    cpu := s, atEntry := r.entry, live := r.live, alignedPC := img.alignedEntry
    alignedSP := a.stack r.stack, alignedReturn := by rw [r.link];exact img.alignedLink
    alignedInput := by rw [input,r.source];exact a.buffer _
    alignedOutput := by rw [r.dest];exact a.placed.outputAligned
    stackAvailable := by rw [r.stack];exact Nat.le_trans (by change 1856 ≤ 2592;decide) g.child_room
    validInput := by rw [src];exact g.buffer_valid _
    validOutput := by rw [r.dest];exact a.placed.dest
    validCode := img.validCode, apart := ?_, stackInput := ?_, stackOutput := ?_
    noCodeWrite := fun x h code => avoid x h (.inl code)
    noConstantWrite := fun x h pool => avoid x h (.inr pool)
    loaded := fun i => path.keeps_code (img.loaded i)
    readInput := fun x h => run.read (a.stackRead x (a.inside x (srcIn x h)))
    readOutput := by rw [r.dest];exact fun x h => run.read (a.outputRead x h)
    writeOutput := by rw [r.dest];exact fun x h => run.write (a.outputWrite x h)
    readFrame := fun x h => run.read (a.stackRead x (g.child_inside x (child x h)))
    writeFrame := fun x h => run.write (a.stackWrite x (g.child_inside x (child x h)))
    readConstants := fun x h => run.read (img.poolRead x h)
    canonical := by rw [compressedPoint,r.source];exact exact_point r.acc.value
    affineConstants := affine_transport img.constants (fun x h =>
      a.unchanged r.acc.stable x (fun k => img.apart x (.inl k) (.inr h)))
  },rfl⟩
  · rw [r.dest]
    exact fun x h => a.placed.outStack x ⟨h.2,a.inside _ (srcIn _ h.1)⟩
  · exact fun x h => g.callee_workspace x ⟨child _ h.2,srcIn _ h.1⟩
  · rw [r.dest]
    exact fun x h => a.placed.outStack x ⟨h.1,g.child_inside _ (child _ h.2)⟩

#print axioms affine_transport
#print axioms Access.encoding

end Crypto.BlsAggregate.ARM64
