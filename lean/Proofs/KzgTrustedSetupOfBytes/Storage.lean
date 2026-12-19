import Proofs.KzgTrustedSetupOfBytes.Slots
import Proofs.KzgTrustedSetupOfBytes.Decode
import Proofs.KzgG1Fft.Results
import Proofs.BlsG2Double.Representation
import Proofs.BlsFp12Mul.Memory

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes

open Crypto.Baseline (Address Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1 Fp G2)
open Crypto.BlsFp6Neg (readFp6 Coefficients)
open Crypto.KzgBitReversal (reversed)

private def point (v : Coefficients) : BlsG2Neg.Point := ⟨v.c0.bytes,v.c1.bytes,v.c2.bytes⟩

private theorem read_g2 (m : Arm64.Memory) (p : Address) :
    point (readFp6 m p) = BlsG2Double.readPoint m p := by
  unfold readFp6 BlsFp6Neg.gatherFp6 BlsFp6Neg.coefficientRegion
  simp only [show BlsFp6Neg.coefficientOffset 0 = 0#64 by rfl,BitVec.add_zero]
  rfl

theorem same_g2 {a : Region} {m n : Arm64.Memory} (valid : a.Valid) (size : a.bytes = 288)
    (keep : ∀ x, a.Contains x → n.cells x = m.cells x) :
    BlsG2Double.readPoint n a.base = BlsG2Double.readPoint m a.base := by
  obtain ⟨base,bytes⟩ := a
  change bytes = 288 at size
  subst bytes
  rw [← read_g2,← read_g2,Crypto.BlsFp12Mul.fp6_bytes_agree n m valid keep]

variable {m n : Arm64.Memory} {out : Address} {v : Input} {p q : Position}

/-- A completed point is the exact Jacobian encoding specified by its decompressor. -/
def Written (v : Input) (out : Address) (m : Arm64.Memory) (p : Position) : Prop :=
  match p with
  | .lagrange i =>
    ∃ x, G1.uncompress (block 48 v.lagrange i.val) = .ok x ∧
      BlsG1Double.readPoint m (Position.slot (.lagrange i) out).base = BlsG1Uncompress.encodePoint x
  | .monomial i =>
    ∃ x, G1.uncompress (block 48 v.monomial i.val) = .ok x ∧
      BlsG1Double.readPoint m (Position.slot (.monomial i) out).base = BlsG1Uncompress.encodePoint x
  | .second i =>
    ∃ x, G2.uncompress (block 96 v.second i.val) = .ok x ∧
      BlsG2Double.readPoint m (Position.slot (.second i) out).base = BlsG2Uncompress.encodePoint x

def Prefix (v : Input) (out : Address) (m : Arm64.Memory) (k : Nat) :=
  ∀ p : Position, p.rank < k → Written v out m p

theorem Written.keep (h : Written v out m p) (valid : (settings out).Valid)
    (eq : ∀ a, (p.slot out).Contains a → n.cells a = m.cells a) : Written v out n p := by
  have b := p.valid valid
  cases p <;> simp only [Written] at h ⊢ <;> obtain ⟨x,hx,e⟩ := h
  · exact ⟨x,hx,(G1Fft.same_point b rfl eq).trans e⟩
  · exact ⟨x,hx,(G1Fft.same_point b rfl eq).trans e⟩
  · exact ⟨x,hx,(same_g2 b rfl eq).trans e⟩

theorem Position.unique (eq : p.rank = q.rank) : p = q := by
  cases p <;> cases q <;> simp only [Position.rank] at eq
  all_goals first | exact congrArg Position.lagrange (Fin.ext eq)
                  | exact congrArg Position.monomial (Fin.ext (Nat.add_left_cancel eq))
                  | exact congrArg Position.second (Fin.ext (Nat.add_left_cancel eq))
                  | omega

theorem Prefix.initial (v : Input) (out : Address) (m : Arm64.Memory) : Prefix v out m 0 :=
  fun _ impossible => (Nat.not_lt_zero _ impossible).elim

theorem Prefix.advance (h : Prefix v out m p.rank) (w : Written v out n p)
    (valid : (settings out).Valid)
    (keep : ∀ a, (settings out).Contains a → ¬(p.slot out).Contains a → n.cells a = m.cells a) :
    Prefix v out n (p.rank+1) := by
  intro q r
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r) with eq | lt
  · exact (Position.unique eq).symm ▸ w
  · exact (h q lt).keep valid fun a hit =>
      keep a (q.inside valid a hit) (fun j => Position.disjoint valid (Nat.ne_of_lt lt) a ⟨hit,j⟩)

#print axioms same_g2
#print axioms Written.keep
#print axioms Position.unique
#print axioms Prefix.initial
#print axioms Prefix.advance

end Crypto.Kzg.TrustedSetupOfBytes
