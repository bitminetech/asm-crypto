import Proofs.X25519.LadderFields
import Reference.X25519Canonical

namespace Crypto.X25519

open Crypto.X25519.Add (FieldElement modulus)
open Crypto.X25519.Mul (RepresentsProduct productReference)
open EthLib.Base.ByteOrder (ofLE ofLE_lt)

def FieldImage.swap (words : FieldImage) (exchange : Bool) : FieldImage :=
  if exchange then fun slot =>
    match slot with
    | .x2 => words .x3
    | .z2 => words .z3
    | .x3 => words .x2
    | .z3 => words .z2
    | other => words other
  else words

theorem FieldImage.swap_project (words : FieldImage) (bit exchange : Bool) :
    project (words.swap exchange).residues bit = (project words.residues bit).swap exchange := by
  cases exchange <;> rfl

theorem FieldImage.swap_u (words : FieldImage) (exchange : Bool) :
    (words.swap exchange).residues .u = words.residues .u := by
  cases exchange <;> rfl

def FieldImage.initial (u : FieldElement) : FieldImage
  | .u | .x3 => u
  | .x2 | .z3 => EthLib.Base.ByteOrder.toLE 32 1
  | _ => EthLib.Base.ByteOrder.toLE 32 0

theorem FieldImage.initial_project (u : FieldElement) :
    project (FieldImage.initial u).residues false = LadderState.initial (ofLE u % modulus) := by
  simp [project, LadderState.initial, FieldImage.initial, FieldImage.residues,
    Nat.mod_eq_of_lt (by decide : 1 < modulus)]

/-- Glue for a machine replay of the checked swaps and 18 field calls. The
index counts public iterations, while every transient field word remains secret. -/
inductive LadderTranscript (scalar : Nat) :
    Nat → FieldImage → Bool → FieldImage → Bool → Prop where
  | nil (words : FieldImage) (previous : Bool) :
      LadderTranscript scalar 0 words previous words previous
  | step {remaining : Nat} {start middle out : FieldImage} {previous last : Bool}
      (work : WorkTranscript workSchedule (start.swap (previous != scalar.testBit remaining)) middle)
      (tail : LadderTranscript scalar remaining middle (scalar.testBit remaining) out last) :
      LadderTranscript scalar (remaining + 1) start previous out last

theorem WorkTranscript.ladder_step {bit previous : Bool} {start out : FieldImage}
    (work : WorkTranscript workSchedule (start.swap (previous != bit)) out) :
    project out.residues bit = ladderStep (start.residues .u) bit (project start.residues previous) ∧
      out.residues .u = start.residues .u := by
  have rounds : out.residues = executeWork (start.swap (previous != bit)).residues := work.residues
  have swap := FieldImage.swap_project start previous (previous != bit)
  have u := FieldImage.swap_u start (previous != bit)
  constructor
  · rw [rounds]
    calc
      _ = ladderStep ((start.swap (previous != bit)).residues .u) bit (project start.residues previous) :=
        work_matches_step _ previous bit _ swap
      _ = _ := congrArg (fun coordinate => ladderStep coordinate bit (project start.residues previous)) u
  · rw [rounds, work_preserves_u]
    exact u

theorem advance_reference {scalar n u u' : Nat} {current next : LadderState}
    (coordinate : u' = u) (step : next = ladderStep u (scalar.testBit n) current) :
    ladderRemaining scalar u' n next = ladderRemaining scalar u (n + 1) current := by
  calc
    ladderRemaining scalar u' n next = ladderRemaining scalar u n next :=
      congrArg (fun value => ladderRemaining scalar value n next) coordinate
    _ = ladderRemaining scalar u n (ladderStep u (scalar.testBit n) current) :=
      congrArg (ladderRemaining scalar u n) step
    _ = ladderRemaining scalar u (n + 1) current := by
      exact (ladderIter.eq_2 (fun n => ladderStep u (scalar.testBit n)) current n).symm

theorem LadderTranscript.refines {scalar rounds : Nat} {start out : FieldImage} {previous last : Bool}
    (executed : LadderTranscript scalar rounds start previous out last) :
    project out.residues last =
      ladderRemaining scalar (start.residues .u) rounds (project start.residues previous) := by
  induction executed with
  | nil => rfl
  | @step remaining start middle out previous last work _ tail =>
    obtain ⟨selected, coordinate⟩ := work.ladder_step
    exact tail.trans (advance_reference coordinate selected)

theorem final_coordinate {words : FieldImage} {inverted output : FieldElement} {previous : Bool}
    (inverse : Invert.RepresentsInverse ((words.swap previous) .z2) inverted)
    (multiply : RepresentsProduct ((words.swap previous) .x2) inverted output) :
    canonicalCoordinate (ofLE output) = affine ((project words.residues previous).swap previous) := by
  let state := project (words.swap previous).residues previous
  rw [← FieldImage.swap_project, affine_correct, canonical_correct _ (by exact ofLE_lt output)]
  have xp : ofLE ((words.swap previous) .x2) ≡ state.x2 [MOD modulus] := (Nat.mod_mod _ _).symm
  have zp : ofLE ((words.swap previous) .z2) ≡ state.z2 [MOD modulus] := (Nat.mod_mod _ _).symm
  have invertedOf : ofLE inverted ≡ ofLE ((words.swap previous) .z2) ^ Invert.exponent [MOD modulus] := inverse
  have inverseEq : ofLE inverted ≡ state.z2 ^ Invert.exponent [MOD modulus] :=
    invertedOf.trans (zp.pow _)
  have product : ofLE output ≡ ofLE ((words.swap previous) .x2) * ofLE inverted [MOD modulus] := multiply
  exact product.trans (xp.mul inverseEq)

/-- The input copy receives the masked u bytes, including any noncanonical
encoding below 2^255. The field projection takes its residue. -/
def initialWords (u : FieldElement) : FieldImage :=
  FieldImage.initial (EthLib.Base.ByteOrder.toLE 32 (decodeU u))

theorem initial_coordinate (u : FieldElement) : (initialWords u).residues .u = decodeU u % modulus := by
  simp only [initialWords, FieldImage.residues, FieldImage.initial, EthLib.Base.ByteOrder.ofLE_toLE]
  have fits : decodeU u < 256 ^ 32 := by have h := decoded_u_bound u; omega
  rw [Nat.mod_eq_of_lt fits]

theorem initial_points (u : FieldElement) :
    project (initialWords u).residues false = LadderState.initial (decodeU u % modulus) := by
  rw [initialWords, FieldImage.initial_project, EthLib.Base.ByteOrder.ofLE_toLE]
  have fits : decodeU u < 256 ^ 32 := by have h := decoded_u_bound u; omega
  rw [Nat.mod_eq_of_lt fits]

structure Initialized (u : FieldElement) (words : FieldImage) : Prop where
  coordinate : words.residues .u = decodeU u % modulus
  points : project words.residues false = LadderState.initial (decodeU u % modulus)

theorem initialWords_initialized (u : FieldElement) : Initialized u (initialWords u) :=
  ⟨initial_coordinate u, initial_points u⟩

theorem LadderTranscript.decoded_refines {scalar u : FieldElement} {rounds : Nat}
    {start out : FieldImage} {last : Bool}
    (initial : Initialized u start)
    (executed : LadderTranscript (decodeScalar scalar) rounds start false out last) :
    project out.residues last = ladderRemaining (decodeScalar scalar) (decodeU u % modulus)
      rounds (LadderState.initial (decodeU u % modulus)) := by
  have path := executed.refines
  rw [initial.coordinate, initial.points] at path
  exact path

private theorem final_swap_congr {s t : LadderState} (h : s = t) :
    s.swap s.previousBit = t.swap t.previousBit :=
  congrArg (fun state : LadderState => state.swap state.previousBit) h

theorem affine_result_of_projection {scalar u : FieldElement} {out : FieldImage} {last : Bool}
    {inverted output : FieldElement}
    (points : project out.residues last = ladderRemaining (decodeScalar scalar) (decodeU u % modulus)
      255 (LadderState.initial (decodeU u % modulus)))
    (inverse : Invert.RepresentsInverse ((out.swap last) .z2) inverted)
    (multiply : RepresentsProduct ((out.swap last) .x2) inverted output) :
    canonicalCoordinate (ofLE output) = sharedCoordinate scalar u := by
  have consistent := final_swap_congr points
  exact (final_coordinate inverse multiply).trans (congrArg affine consistent)

theorem LadderTranscript.affine_result {scalar u : FieldElement} {start out : FieldImage} {last : Bool}
    {inverted output : FieldElement}
    (initial : Initialized u start)
    (executed : LadderTranscript (decodeScalar scalar) 255 start false out last)
    (inverse : Invert.RepresentsInverse ((out.swap last) .z2) inverted)
    (multiply : RepresentsProduct ((out.swap last) .x2) inverted output) :
    canonicalCoordinate (ofLE output) = sharedCoordinate scalar u := by
  exact affine_result_of_projection (executed.decoded_refines initial) inverse multiply

end Crypto.X25519
