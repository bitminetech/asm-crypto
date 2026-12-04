import Proofs.X25519.LadderSchedule
import Reference.Curve25519Sub
import Reference.X25519MulA24

namespace Crypto.X25519

open Crypto.X25519.Add (FieldElement modulus RepresentsSum)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.MulA24 (RepresentsScale)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)
open EthLib.Base.ByteOrder (ofLE)

def FieldImage := Slot → FieldElement

def FieldImage.residues (words : FieldImage) : WordImage :=
  fun slot => ofLE (words slot) % modulus

def FieldImage.store (words : FieldImage) (dest : Slot) (value : FieldElement) : FieldImage :=
  fun slot => if slot = dest then value else words slot

def Work.returned (words : FieldImage) (job : Work) (value : FieldElement) : Prop :=
  match job with
  | .add _ l r => RepresentsSum (words l) (words r) value
  | .sub _ l r => RepresentsDifference (words l) (words r) value
  | .mul _ l r => RepresentsProduct (words l) (words r) value
  | .scale _ i => RepresentsScale (words i) value

def Work.target : Work → Slot
  | .add dest .. | .sub dest .. | .mul dest .. | .scale dest .. => dest

private theorem sub_normalize (a b : FieldElement) :
    Crypto.Reference.Curve25519Sub.differenceReference a b =
      subMod (ofLE a % modulus) (ofLE b % modulus) := by
  have mods : Crypto.Reference.Curve25519Sub.modulus = modulus := rfl
  unfold Crypto.Reference.Curve25519Sub.differenceReference subMod
  simp only [mods, Nat.mod_mod]
  have below := Nat.mod_lt (ofLE b) (by decide : 0 < modulus)
  have decomposition := Nat.mod_add_div (ofLE a) modulus
  have identity : ofLE a + modulus - ofLE b % modulus =
      (ofLE a % modulus + modulus - ofLE b % modulus) + modulus * (ofLE a / modulus) := by omega
  rw [identity, Nat.add_mul_mod_self_left]

theorem Work.returned_residues {job : Work} {words : FieldImage} {value : FieldElement}
    (returned : job.returned words value) :
    (words.store job.target value).residues = job.run words.residues := by
  funext slot
  cases job with
  | add dest l r =>
    change ofLE value % modulus = (ofLE (words l) + ofLE (words r)) % modulus at returned
    have reduced := returned.trans (Nat.add_mod (ofLE (words l)) (ofLE (words r)) modulus)
    by_cases h : slot = dest <;>
      simp only [FieldImage.residues, FieldImage.store, Work.target, Work.run, Work.runWith, WordImage.store, h, if_true, if_false, reduced, addMod]
  | sub dest l r =>
    change ofLE value % modulus = Crypto.Reference.Curve25519Sub.differenceReference (words l) (words r) at returned
    have valueEq := returned.trans (sub_normalize (words l) (words r))
    by_cases h : slot = dest <;>
      simp only [FieldImage.residues, FieldImage.store, Work.target, Work.run, Work.runWith, WordImage.store, h, if_true, if_false, valueEq]
  | mul dest l r =>
    change ofLE value % modulus = (ofLE (words l) * ofLE (words r)) % modulus at returned
    have reduced := returned.trans (Nat.mul_mod (ofLE (words l)) (ofLE (words r)) modulus)
    by_cases h : slot = dest <;>
      simp only [FieldImage.residues, FieldImage.store, Work.target, Work.run, Work.runWith, WordImage.store, h, if_true, if_false, reduced, mulMod]
  | scale dest i =>
    change ofLE value % modulus = (ofLE (words i) * 121665) % modulus at returned
    have reduced : ofLE value % modulus = (121665 * (ofLE (words i) % modulus)) % modulus := by
      calc
        _ = (ofLE (words i) * 121665) % modulus := returned
        _ = (121665 * ofLE (words i)) % modulus := by rw [Nat.mul_comm]
        _ = _ := by simp only [Nat.mul_mod, Nat.mod_mod]
    by_cases h : slot = dest <;>
      simp only [FieldImage.residues, FieldImage.store, Work.target, Work.run, Work.runWith, WordImage.store, h, if_true, if_false, reduced, mulMod]

/-- One field-product witness per proved store. Each step takes the preceding
word image, including noncanonical representatives produced by earlier calls. -/
inductive WorkTranscript : List Work → FieldImage → FieldImage → Prop where
  | nil (state : FieldImage) : WorkTranscript [] state state
  | cons {job : Work} {rest : List Work} {state out : FieldImage} (value : FieldElement) :
      job.returned state value → WorkTranscript rest (state.store job.target value) out →
      WorkTranscript (job :: rest) state out

theorem WorkTranscript.residues {plan : List Work} {state out : FieldImage}
    (executed : WorkTranscript plan state out) :
    out.residues = plan.foldl Work.run state.residues := by
  induction executed with
  | nil => rfl
  | @cons job rest state out value returned _ ih =>
    rw [List.foldl_cons, ← Work.returned_residues returned]
    exact ih

end Crypto.X25519
