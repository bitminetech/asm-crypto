import Proofs.KzgVerifyCellKzgProofBatch.TotalSource
import Proofs.KzgFft.Arithmetic
import Proofs.KzgFft.LeafResult

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Totals
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged)
open BatchInverse (residue scalar_same)
open Table (Prefix Room)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)
open FrInverse (encodeValue encoded_canonical)

variable {m t n : Arm64.Memory} {l : Layout} {v : Input} {p : Prefix} {a : Values}
  {i d : Nat} {f : Stack} {left right out : Address} {x y : Fr}

theorem add_result (h : Fft.LeafResult FrAdd.referenceBytes m t left right out)
    (one : residue m left = encodeValue x) (two : residue m right = encodeValue y) :
    residue t out = encodeValue (x+y) := by
  have encoded (z : Fr) : ofLE (toLE 32 (encodeValue z)) = encodeValue z := by
    rw [ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical z).trans (by decide))]
  have eq := h.value
  rw [one,two] at eq
  have answer := congrArg ofLE (eq.trans (Fft.Field.answer .add (encoded x) (encoded y)))
  have fits : residue t out < 256^32 := (Crypto.P256.ModAdd.ARM64.readLimbs t out).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt fits,encoded] at answer
  exact answer

structure Operands (l : Layout) (v : Input) (p : Prefix) (a : Values)
    (i d : Nat) (m : Arm64.Memory) : Prop where
  batch : Batch p a v
  lt : i < v.commitments.size
  bound : d < p.keys.size
  pos : d = p.places[i]'(lt.trans_eq batch.places.symm)
  first : residue m (cell l v d).base =
    encodeValue ((prefixSum p a i)[d]'(bound.trans_eq (size p a i).symm))
  second : residue m (Powers.cell l v i).base =
    encodeValue (a.powers[i]'(lt.trans_eq batch.powers.symm))

theorem operands (r : Room l v f) (h : Stored l v p a i m) (src : Source l v p a m)
    (lt : i < v.commitments.size) (pos : d = p.places[i]'(lt.trans_eq h.batch.places.symm))
    (keep : Unchanged m t (l.scratch v)) : Operands l v p a i d t := by
  have bound : d < p.keys.size := pos.symm ▸ place p i _
  have dest := location r (bound.trans_le h.batch.short)
  have power := Powers.location r lt
  have wt := Columns.usable r.space.valid r.ready 6 (by decide)
  have rp := Columns.usable r.space.valid r.ready 5 (by decide)
  refine ⟨h.batch,lt,bound,pos,?_,?_⟩
  · exact (scalar_same dest.1 rfl (fun q hit => keep q (wt.inside q (dest.2 q hit)))).trans
      (h.values d bound)
  · exact (scalar_same power.1 rfl (fun q hit => keep q (rp.inside q (power.2.1 q hit)))).trans
      (src.powers i _)

theorem Operands.canonical (h : Operands l v p a i d m) :
    residue m (cell l v d).base < FrSub.modulus ∧
    residue m (Powers.cell l v i).base < FrSub.modulus := by
  rw [h.first,h.second]
  exact ⟨encoded_canonical _,encoded_canonical _⟩

theorem Operands.update (h : Operands l v p a i d m) (r : Room l v f)
    {old : Arm64.Memory} (prior : Stored l v p a i old)
    (effect : Fft.LeafResult FrAdd.referenceBytes m t (cell l v d).base (Powers.cell l v i).base out)
    (copy : residue n (cell l v d).base = residue t out)
    (frame : ∀ q, (area l v).Contains q → ¬(cell l v d).Contains q → n.cells q = old.cells q) : Stored l v p a (i+1) n := by
  refine prior.step r h.lt h.pos ?_ frame
  intro hd
  exact copy.trans (add_result effect h.first h.second)

#print axioms add_result
#print axioms operands
#print axioms Operands.canonical
#print axioms Operands.update
end Crypto.Kzg.VerifyCellKzgProofBatch.Totals
