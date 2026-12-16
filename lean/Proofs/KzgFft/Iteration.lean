import Proofs.KzgFft.Effects

set_option autoImplicit false
set_option maxRecDepth 6000
namespace Crypto.Kzg.Fft
open Crypto.Kzg.BatchInverse (Stack residue slot Outside Stored FieldCall)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {f : Stack} {m h j : Nat} {a b c t u : Arm64.Memory}
  {x roots : Vector Fr (2^r.k)} {size : 2^r.k = m*(2*h)}

abbrev coords (r : Request) (m h j : Nat) := pair r.n m h j r.inverse

structure Current (r : Request) (x roots : Vector Fr (2^r.k))
    {m h : Nat} (size : 2^r.k = m*(2*h)) (j : Nat) (a : Arm64.Memory) : Prop where
  stage : PartialStage (table roots r.inverse) x size j (cells r.state a)
  stable : Represents (cells r.roots a) roots

theorem Current.move (p : Current r x roots size j a) (l : Layout r f)
    (inside : Outside f.area a b) : Current r x roots size j b :=
  ⟨fun i hi => (state_same l inside hi).trans (p.stage i hi),
    fun i hi => (roots_same l inside hi).trans (p.stable i hi)⟩

theorem Current.mul (p : Current r x roots size j a) (hj : j < m*h) (f : Stack) :
    Inputs r f (coords r m h j) .mul a
      (x[high h j]'(high_lt size hj))
      ((table roots r.inverse)[twiddle m h j]'(root_lt size hj)) :=
  ⟨(p.stage.inputs hj).2,read_twiddle p.stable _ _ (root_lt size hj)⟩

theorem Current.sub (p : Current r x roots size j a) (l : Layout r f) (hj : j < m*h)
    (mul : FieldCall f (temp f) a b (product (table roots r.inverse) x size hj)) :
    Inputs r f (coords r m h j) .sub b
      (x[low h j]'(low_lt size hj)) (product (table roots r.inverse) x size hj) :=
  sub_inputs l (pair_valid size hj _) (p.stage.inputs hj).1 mul

theorem Current.advance (p : Current r x roots size j a) (hj : j < m*h)
    (updated : Butterfly r (coords r m h j) a b
      (x[low h j]'(low_lt size hj)) (product (table roots r.inverse) x size hj)) :
    PartialStage (table roots r.inverse) x size (j+1) (cells r.state b) :=
  p.stage.advance hj ⟨updated.sum,updated.difference,updated.other⟩

theorem PartialStage.move (p : PartialStage roots x size j (cells r.state a)) (l : Layout r f)
    (inside : Outside f.area a b) : PartialStage roots x size j (cells r.state b) :=
  fun i hi => (state_same l inside hi).trans (p i hi)

def scaleCoords (i : Nat) : Coords := ⟨i,0,0⟩

def Scaled (r : Request) (f : Stack) (x : Vector Fr (2^r.k)) (j : Nat) (a : Arm64.Memory) :=
  PartialNormalize x j (cells r.state a) ∧ residue a (acc f).base = encodeValue (scale r.k)

theorem scale_start (l : Layout r f) (p : Represents (cells r.state a) x)
    (setup : Outside f.area a b)
    (double : Applied r f (scaleCoords 0) .double b c (half r.k) (half r.k)) :
    Scaled r f x 0 c := by
  have keep := setup.trans (accumulator_effect l double)
  have q : Represents (cells r.state c) x := fun i hi => (state_same l keep hi).trans (p i hi)
  have result : residue c (acc f).base = encodeValue (half r.k + half r.k) := double.result
  rw [scale_eq l.valid.bound] at result
  exact ⟨q.normalize_start,result⟩

theorem Scaled.input (p : Scaled r f x j a) (hj : j < r.n) :
    Inputs r f (scaleCoords j) .scale a (x[j]'hj) (scale r.k) :=
  ⟨p.1.input hj,p.2⟩

theorem Scaled.advance (p : Scaled r f x j a) (l : Layout r f) (hj : j < r.n)
    (mul : Applied r f (scaleCoords j) .scale a b (x[j]'hj) (scale r.k))
    (copy : Stored (slot r.state j) b c (residue b (temp f).base)) :
    Scaled r f x (j+1) c :=
  ⟨scale_advance (i := scaleCoords j) l hj p.1 mul copy,(scale_kept (i := scaleCoords j) l hj mul copy).trans p.2⟩

#print axioms Current.advance
#print axioms Scaled.advance
end Crypto.Kzg.Fft
