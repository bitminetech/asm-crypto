import Proofs.KzgEvaluate.Operands
import Reference.KzgFrAdd

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.BatchInverse (Stack slot FieldCall residue)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical encode_mul)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

namespace Field

def value : Field → Fr → Fr → Fr
  | .sub | .minus => fun a b => a - b
  | .scale | .weight | .factor | .finish => fun a b => a * b
  | .add => fun a b => a + b

def referenceBytes : Field → FrSub.ScalarBytes → FrSub.ScalarBytes → FrSub.ScalarBytes
  | .sub | .minus => FrSub.referenceBytes
  | .scale | .weight | .factor | .finish => FrMul.referenceBytes
  | .add => FrAdd.referenceBytes

theorem answer (op : Field) {a b : Fr} {x y : FrSub.ScalarBytes}
    (hx : ofLE x = encodeValue a) (hy : ofLE y = encodeValue b) :
    referenceBytes op x y = toLE 32 (encodeValue (op.value a b)) := by
  have add_eq := FrAdd.reference_modular x y (hx.symm ▸ encoded_canonical a)
    (hy.symm ▸ encoded_canonical b)
  cases op <;> simp only [referenceBytes,value,FrSub.referenceBytes,FrMul.referenceBytes,
    FrAdd.referenceBytes,add_eq,hx,hy,QuotientInDomain.add,QuotientInDomain.sub,encode_mul]

end Field

structure Inputs (r : Request) (f : Stack) (i : Nat) (op : Field) (m : Arm64.Memory) (a b : Fr) : Prop where
  left : residue m (op.left r f i).base = encodeValue a
  right : residue m (op.right r f i).base = encodeValue b

abbrev Applied (r : Request) (f : Stack) (i : Nat) (op : Field) (m n : Arm64.Memory) (a b : Fr) :=
  FieldCall f (op.dest r f i) m n (op.value a b)

variable {r : Request} {f : Stack} {i : Nat} {m n : Arm64.Memory} {op : Field} {a b : Fr}

theorem Inputs.canonical (h : Inputs r f i op m a b) :
    residue m (op.left r f i).base < modulus ∧ residue m (op.right r f i).base < modulus := by
  rw [h.left,h.right]
  exact ⟨encoded_canonical _,encoded_canonical _⟩

theorem Inputs.apply (h : Inputs r f i op m a b)
    (fixed : ∀ p, ¬f.callee.Contains p → ¬(op.dest r f i).Contains p → n.cells p = m.cells p)
    (eq : toLE 32 (residue n (op.dest r f i).base) =
      op.referenceBytes (toLE 32 (residue m (op.left r f i).base))
        (toLE 32 (residue m (op.right r f i).base))) : Applied r f i op m n a b := by
  have fits (x : Fr) : encodeValue x < 256^32 := (encoded_canonical x).trans (by decide)
  have encoded (x : Fr) : ofLE (toLE 32 (encodeValue x)) = encodeValue x := by
    rw [ofLE_toLE,Nat.mod_eq_of_lt (fits x)]
  rw [h.left,h.right,Field.answer op (encoded a) (encoded b)] at eq
  have exactValue := congrArg ofLE eq
  have dest : residue n (op.dest r f i).base < 256^32 :=
    (Crypto.P256.ModAdd.ARM64.readLimbs n (op.dest r f i).base).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt dest,encoded] at exactValue
  exact ⟨exactValue,fixed⟩

#print axioms Inputs.apply
end Crypto.Kzg.Evaluate
