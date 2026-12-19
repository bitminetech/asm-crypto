import Proofs.KzgTrustedSetupOfBytes.Item

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address)
open EthLib.Cryptography.Bls (G1 G2)
open Crypto.BlsMillerLoop (Stack)

variable {v : Input} {l : Layout v} {m n : Arm64.Memory} {k : Stack} {r : BitVec 64}

def Parsed (v : Input) (out : Address) (m : Arm64.Memory) (p : Position) (r : BitVec 64) :=
  (r = 0 → Written v out m p) ∧ (r ≠ 0 → ∀ q, ¬Decoded v q)

theorem Parsed.lagrange {i : Fin 4096}
    (code : r = BlsG1Uncompress.status (block 48 v.lagrange i.val))
    (point : ∀ p, BlsG1Uncompress.reference (block 48 v.lagrange i.val) = some p →
      BlsG1Double.readPoint m (Position.slot (.lagrange i) l.out).base = p) :
    Parsed v l.out m (.lagrange i) r := by
  unfold BlsG1Uncompress.status BlsG1Uncompress.reference at code
  unfold BlsG1Uncompress.reference at point
  cases h : G1.uncompress (block 48 v.lagrange i.val) with
  | ok x =>
    rw [h] at code point
    exact ⟨fun _ => ⟨x,h,point _ rfl⟩,fun ne => (ne code).elim⟩
  | error e =>
    rw [h] at code
    have f : r = 10 := code
    refine ⟨fun eq => by rw [f] at eq; contradiction,fun _ q d => ?_⟩
    have g := d.lagrange i
    rw [h] at g
    contradiction

theorem Parsed.monomial {i : Fin 4096}
    (code : r = BlsG1Uncompress.status (block 48 v.monomial i.val))
    (point : ∀ p, BlsG1Uncompress.reference (block 48 v.monomial i.val) = some p →
      BlsG1Double.readPoint m (Position.slot (.monomial i) l.out).base = p) :
    Parsed v l.out m (.monomial i) r := by
  unfold BlsG1Uncompress.status BlsG1Uncompress.reference at code
  unfold BlsG1Uncompress.reference at point
  cases h : G1.uncompress (block 48 v.monomial i.val) with
  | ok x =>
    rw [h] at code point
    exact ⟨fun _ => ⟨x,h,point _ rfl⟩,fun ne => (ne code).elim⟩
  | error e =>
    rw [h] at code
    have f : r = 10 := code
    refine ⟨fun eq => by rw [f] at eq; contradiction,fun _ q d => ?_⟩
    have g := d.monomial i
    rw [h] at g
    contradiction

theorem Parsed.second {i : Fin 65}
    (code : r = BlsG2Uncompress.status (block 96 v.second i.val))
    (point : ∀ p, BlsG2Uncompress.reference (block 96 v.second i.val) = some p →
      BlsG2Double.readPoint m (Position.slot (.second i) l.out).base = p) :
    Parsed v l.out m (.second i) r := by
  unfold BlsG2Uncompress.status BlsG2Uncompress.reference at code
  unfold BlsG2Uncompress.reference at point
  cases h : G2.uncompress (block 96 v.second i.val) with
  | ok x =>
    rw [h] at code point
    exact ⟨fun _ => ⟨x,h,point _ rfl⟩,fun ne => (ne code).elim⟩
  | error e =>
    rw [h] at code
    have f : r = 10 := code
    refine ⟨fun eq => by rw [f] at eq; contradiction,fun _ q d => ?_⟩
    have g := d.second i
    rw [h] at g
    contradiction


theorem Parsed.invalid {p : Position} (h : Parsed v l.out n p r) (bad : r ≠ 0)
    (effect : Effect l.out k m n) : Answer l k m n 21 :=
  Answer.reject effect (h.2 bad)

#print axioms Parsed.lagrange
#print axioms Parsed.monomial
#print axioms Parsed.second
#print axioms Parsed.invalid

end Crypto.Kzg.TrustedSetupOfBytes
