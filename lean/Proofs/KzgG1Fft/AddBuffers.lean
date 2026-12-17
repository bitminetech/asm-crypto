import Proofs.KzgG1Fft.Prelude
import Proofs.BlsG1Mul.RISCVStandardCanonical

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.BlsG1Double (readPoint pointRegion decode onCurve pointValue point_value decode_coordinates)
open Crypto.BlsG1Add (source inputValue)
open Crypto.BlsFpNeg (modulus)

def Addition (op : Site) := op = .diff ∨ op = .sum

structure AddBuffers (r : Request) (f : Stack) (m : Arm64.Memory) (l : Crypto.BlsG1Add.Layout) : Prop where
  input : ∀ side, Block r f (pointRegion (source l side)) 144
  output : Dest r f (pointRegion l.destination) 144
  separate : ∀ side, (pointRegion l.destination).Disjoint (pointRegion (source l side))
  points : ∀ side, PointInput m (pointRegion (source l side))

variable {r : Request} {f : Stack} {m : Arm64.Memory} {l : Crypto.BlsG1Add.Layout}
  {op : Site} {c : Cursor}

theorem Addition.third (h : Addition op) : op = .mul ∨ op = .diff ∨ op = .sum := .inr h

theorem Addition.second (h : Addition op) :
    op.arg1 r f c = (op.second r f c).base := by
  rcases h with rfl | rfl <;> rfl

theorem Addition.width (h : Addition op) : op.width = 144 ∧ op.rightWidth = 144 := by
  rcases h with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem Addition.result (h : Addition op) {t : Arm64.Memory}
    (eq : pointValue t (op.dest r f c).base =
      Crypto.BlsG1Add.reference (readPoint m (op.first r f c).base) (readPoint m (op.second r f c).base)) :
    ChildResult r f c m t op := by
  rcases h with rfl | rfl <;> exact eq

theorem Addition.regions (h : Addition op) (u : Operands r f c op)
    (data : ChildInputs r f c m op) (x : l.first = (op.first r f c).base)
    (y : l.second = op.arg1 r f c) (z : l.destination = (op.dest r f c).base) :
    AddBuffers r f m l := by
  have eq {a : Region} (w : a.bytes = 144) : pointRegion a.base = a := by
    unfold pointRegion
    rw [← w]
  have first : pointRegion (source l false) = op.first r f c := by
    change pointRegion l.first = _
    rw [x,eq (u.x.width.trans h.width.1)]
  have second : pointRegion (source l true) = op.second r f c := by
    change pointRegion l.second = _
    rw [y,h.second,eq (u.y.width.trans h.width.2)]
  have dest : pointRegion l.destination = op.dest r f c := by
    rw [z,eq (u.z.width.trans h.width.1)]
  have inputs : PointInput m (op.first r f c) ∧ PointInput m (op.second r f c) := by
    rcases h with rfl | rfl <;> exact data
  constructor
  · rintro (_ | _)
    · rw [first,← h.width.1];exact u.x
    · rw [second,← h.width.2];exact u.y
  · rw [dest,← h.width.1];exact u.z
  · rintro (_ | _)
    · rw [first,dest];exact u.first
    · rw [second,dest];exact u.second
  · rintro (_ | _)
    · rw [first];exact inputs.1
    · rw [second];exact inputs.2

theorem AddBuffers.canonical (h : AddBuffers r f m l) (side : Bool) (i : Fin 3) :
    inputValue l m side i < modulus := by
  have valid : Crypto.BlsG1Neg.Valid (readPoint m (source l side)) := (h.points side).1
  exact Crypto.BlsG1Mul.Standard.RISCV64.canonical_point_value
    ((point_value m (source l side)).trans (decode_coordinates _ valid).symm) i

#print axioms AddBuffers.canonical
#print axioms Addition.regions
end Crypto.Kzg.G1Fft
