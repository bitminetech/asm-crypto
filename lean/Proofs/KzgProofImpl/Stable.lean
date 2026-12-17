import Proofs.KzgProofImpl.Triple
import Proofs.KzgQuotientInDomain.Stream

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
namespace Crypto.Kzg.ProofImpl

open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.Kzg.BatchInverse (slot residue words words_same Stack)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encoded_canonical decode_encodeValue)
open Crypto.Kzg.QuotientInDomain (Holds Stream Prefix domain domain_length Generated values)
open EthLib.Cryptography.Kzg (TrustedSetup computeQuotientEvalWithinDomain)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {st : TrustedSetup} {m n k u : Arm64.Memory} {f : Stack} {a : Region}
    {z y w p x v : Fr} {ws ps vs xs : List Fr} {i : Nat}

open Crypto.Kzg.G1Fft (same_point pointSlot)

namespace Request
variable {b : Request}

theorem Setup.keep (h : Setup b st m) (valid : b.Valid)
    (eq : ∀ p, b.setup.Contains p → n.cells p = m.cells p) : Setup b st n := by
  have same (i : Nat) (hi : i < 4096) :
      Crypto.BlsG1Double.readPoint n (pointSlot b.lagrange i).base =
      Crypto.BlsG1Double.readPoint m (pointSlot b.lagrange i).base := by
    have fit : 144 * i + 144 ≤ b.lagrange.bytes := by
      change 144 * i + 144 ≤ 589824
      omega
    exact same_point (a := pointSlot b.lagrange i)
      (regionSlice_valid _ _ _ valid.lagrange_valid fit) rfl
      (fun p hp => eq p (valid.lagrange_inside p (regionSlice_inside _ _ _ valid.lagrange_valid fit p hp)))
  have cells (i : Nat) (hi : i < 4096) : G1Fft.cells b.lagrange n i = G1Fft.cells b.lagrange m i := by
    rw [G1Fft.cells,G1Fft.cells,same i hi]
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [same i hi]
    exact h.data i hi
  · intro i hi
    rw [cells i hi]
    exact h.curve i hi
  · rw [← h.value]
    apply congrArg Vector.toArray
    apply Vector.ext
    intro i hi
    rw [G1Lincomb.Request.src,G1Lincomb.Request.src,Vector.getElem_ofFn,Vector.getElem_ofFn]
    exact cells i hi

end Request

def Fixed (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.shared p → n.cells p = m.cells p

structure Stable (r : Request) (m n : Arm64.Memory) : Prop where
  shared : Fixed r m n
  value : Holds r.value m n

def Still (r : Request) (m n : Arm64.Memory) :=
  ∀ p, r.live p → n.cells p = m.cells p

theorem Fixed.trans (h : Fixed r m n) (g : Fixed r n k) : Fixed r m k :=
  fun p hp => (g p hp).trans (h p hp)

theorem Fixed.setup (h : Fixed r m n) (ok : r.Valid) (initial : r.Setup st m) :
    r.Setup st n := initial.keep ok (fun p hp => h p (.inl hp))

theorem Fixed.point (h : Fixed r m n) : Holds r.point m n :=
  fun p hp => h p (.inr (.inl hp))

theorem Fixed.input (h : Fixed r m n) : Holds r.input m n :=
  fun p hp => h p (.inr (.inr hp))

theorem Fixed.inputs (h : Fixed r m n) (ok : r.Valid) :
    r.eval.inputs n = r.eval.inputs m := by
  apply words_same (a := r.input) ok.input _ _ (by change 32*(0+4096) ≤ 131072; decide)
  intro j _ hj p hp
  exact h.input p (regionSlice_inside _ _ _ ok.input (by change 32*j+32 ≤ 131072;omega) p hp)

theorem Fixed.eval (h : Fixed r m n) (ok : r.Valid) :
    r.eval.atZ n = r.eval.atZ m ∧ r.eval.polynomial n = r.eval.polynomial m :=
  ⟨congrArg decodeValue (h.point.residue_eq ok.point rfl),
    congrArg (List.map decodeValue) (h.inputs ok)⟩

theorem Fixed.canonical (h : Fixed r m n) (ok : r.Valid) (c : r.eval.Canonical m) :
    r.eval.Canonical n := by
  refine ⟨(h.point.residue_eq ok.point rfl).symm ▸ c.z,?_⟩
  rw [h.inputs ok]
  exact c.poly

theorem Stable.trans (h : Stable r m n) (g : Stable r n k) : Stable r m k :=
  ⟨h.shared.trans g.shared,h.value.trans g.value⟩

theorem Still.stable (h : Still r m n) : Stable r m n :=
  ⟨fun p hp => h p (.inl hp),fun p hp => h p (.inr (.inr (.inr hp)))⟩

theorem Still.hold (h : Still r m n) (inside : ∀ p, a.Contains p → r.scratch.Contains p) :
    Holds a m n := fun p hp => h p (.inr (.inl (inside p hp)))

theorem Still.of_stack (l : Layout r f) (h : BatchInverse.Outside f.area m n) :
    Still r m n := fun p hp => h p (l.apart p hp)

theorem stream_start (c : r.eval.Canonical m) :
    Stream r.input m 0 (r.eval.polynomial m) := by
  unfold QuotientInDomain.Stream
  rw [r.eval.poly_length,c.poly_eq]
  rfl

theorem stream_keep (s : Stream a m i xs) (ok : a.Valid) (width : a.bytes = 131072)
    (count : i+xs.length = 4096) (h : Holds a m n) : Stream a n i xs :=
  s.keep ok (by omega) h

theorem hold_prefix (h : Holds a m n) (ok : a.Valid) (width : a.bytes = 131072)
    (bound : i ≤ 4096) : Prefix a i m n := by
  intro j hj
  have fits : 32*j+32 ≤ a.bytes := by omega
  exact BatchInverse.scalar_same (a := slot a j) (regionSlice_valid _ _ _ ok fits) rfl
    (fun p hp => h p (regionSlice_inside _ _ _ ok fits p hp))

#print axioms Fixed.canonical
end Crypto.Kzg.ProofImpl
