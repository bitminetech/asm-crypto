import Proofs.KzgEvaluate.LiteralStore
set_option autoImplicit false

namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (Stack FieldCall Stored residue slot Outside scalar_same)
open Crypto.Kzg.QuotientInDomain (Generated)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

structure PowerInput (r : Request) (f : Stack) (m : Arm64.Memory) (z : Fr) : Prop where
  input : residue m r.z = encodeValue z
  exponent : residue m (acc f).base = 4096

variable {r : Request} {f : Stack} {m n k h t : Arm64.Memory} {z a : Fr}

theorem PowerInput.start (l : Layout r f) (point : residue m r.z = encodeValue z)
    (stored : Stored (acc f) m n (literalWords false).value) : PowerInput r f n z :=
  ⟨(scalar_same l.valid.z rfl (fun p hp => stored.frame p (fun e =>
    (l.locals (a := r.point) (fun _ x => .inl (.inl x))).2 p ⟨e,hp⟩))).trans point,stored.result⟩

theorem preserved_sum (l : Layout r f) (stored : Stored (acc f) m n (literalWords false).value)
    (pow : FieldCall f (temp f) n k (Fr.powNat z 4096)) :
    Outside f.area m k :=
  fun p hp => (temporary_effect l pow p hp).trans (stored.frame p (mt (l.accInside p) hp))

theorem minus_inputs (l : Layout r f) (gen : Generated r.roots m)
    (stored : Stored (acc f) m n (literalWords false).value)
    (pow : FieldCall f (temp f) n k (Fr.powNat z 4096)) :
    Inputs r f 0 .minus k (Fr.powNat z 4096) Fr.one := by
  have same := preserved_sum l stored pow
  have next := Generated.keep (r := r) gen l.valid
    (n := k) (fun p hp => same p (l.apart p (.inr (.inl (l.valid.rootPart p hp)))))
  exact ⟨pow.result,first_root (r := r) next⟩

theorem factor_inputs (l : Layout r f) (saved : residue m r.result = encodeValue a)
    (stored : Stored (acc f) m n (literalWords false).value)
    (pow : FieldCall f (temp f) n k (Fr.powNat z 4096))
    (sub : Applied r f 0 .minus k h (Fr.powNat z 4096) Fr.one) :
    Inputs r f 0 .factor h a (Fr.powNat z 4096 - Fr.one) := by
  have same := preserved_sum l stored pow
  have next := accumulator_effect l sub
  refine ⟨Eq.trans ?_ saved,sub.result⟩
  apply scalar_same l.valid.result rfl
  intro p hp
  have away := l.apart p (.inr (.inr hp))
  exact (next _ away).trans (same _ away)

theorem finish_inputs (l : Layout r f)
    (prod : Applied r f 0 .factor m n a (Fr.powNat z 4096 - Fr.one))
    (recip : Stored (acc f) n k (literalWords true).value) :
    Inputs r f 0 .finish k (a * (Fr.powNat z 4096 - Fr.one)) (Fr.ofNat 4096).inverse :=
  ⟨(scalar_same l.temporary.valid rfl (fun p hp =>
    recip.frame p (fun e => l.split p ⟨hp,e⟩))).trans prod.result,recip.result.trans width_literal⟩

end Crypto.Kzg.Evaluate
