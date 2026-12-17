import Proofs.KzgG1Fft.Results

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft
open Crypto.Baseline (Region)
open Crypto.Kzg.BatchInverse (Stack flip_disjoint residue)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.BlsG1Double (readPoint decode onCurve)
open EthLib.Cryptography.Bls (Fr)

inductive Site where
  | canonical | mul | neg | diff | sum
  deriving DecidableEq

namespace Site

def first (r : Request) (f : Stack) (c : Cursor) : Site → Region
  | .canonical => factor r c
  | .mul => hiSlot r c
  | .neg => mulSlot f
  | .diff | .sum => loSlot r c

/-- For unary calls the second input is unused. -/
def second (r : Request) (f : Stack) (c : Cursor) : Site → Region
  | .canonical => factor r c
  | .mul => scalar f
  | .neg | .sum => mulSlot f
  | .diff => buffer f

def dest (r : Request) (f : Stack) (c : Cursor) : Site → Region
  | .canonical => scalar f
  | .mul => mulSlot f
  | .neg | .sum => buffer f
  | .diff => hiSlot r c

def arg1 (r : Request) (f : Stack) (c : Cursor) (op : Site) :=
  match op with
  | .canonical | .neg => (op.dest r f c).base
  | _ => (op.second r f c).base

def width : Site → Nat
  | .canonical => 32
  | _ => 144

def rightWidth : Site → Nat
  | .canonical | .mul => 32
  | _ => 144

end Site

structure Operands (r : Request) (f : Stack) (c : Cursor) (op : Site) : Prop where
  x : Block r f (op.first r f c) op.width
  y : Block r f (op.second r f c) op.rightWidth
  z : Dest r f (op.dest r f c) op.width
  first : (op.dest r f c).Disjoint (op.first r f c)
  second : (op.dest r f c).Disjoint (op.second r f c)

variable {r : Request} {f : Stack} {c : Cursor}

theorem Layout.blocks (l : Layout r f) (hc : c.Valid r.k) (op : Site) : Operands r f c op := by
  have left := l.data hc.lo
  have right := l.data hc.hi
  have away := l.away 0 144 (by decide) hc.hi
  have temp := l.separate 0 144 144 144 (by decide) (by decide)
  cases op with
  | canonical =>
    have sep : (scalar f).Disjoint (factor r c) :=
      l.disjoint 288 32 (by decide) (fun p hp => .inl (l.valid.root hc.root p hp))
    exact ⟨l.root hc,l.root hc,l.key,sep,sep⟩
  | mul => exact ⟨right.toBlock,l.key.toBlock,l.temp,away,l.separate 0 144 288 32 (by decide) (by decide)⟩
  | neg => exact ⟨l.temp.toBlock,l.temp.toBlock,l.work,flip_disjoint temp,flip_disjoint temp⟩
  | diff => exact ⟨left.toBlock,l.work.toBlock,right,flip_disjoint (l.valid.below c.order hc.hi),
      flip_disjoint (l.away 144 144 (by decide) hc.hi)⟩
  | sum => exact ⟨left.toBlock,l.temp.toBlock,l.work,l.away 144 144 (by decide) hc.lo,flip_disjoint temp⟩

/-- Values common to the five calls in one butterfly, in one execution. -/
structure Sample where
  lo : Point
  hi : Point
  root : Fr

def Sample.term (v : Sample) := Crypto.BlsG1Mul.reference v.root.val v.hi

def Inputs (r : Request) (f : Stack) (c : Cursor) (m : Arm64.Memory) (v : Sample) : Site → Prop
  | .canonical => residue m (factor r c).base = encodeValue v.root
  | .mul => HasPoint m (hiSlot r c) v.hi ∧ residue m (scalar f).base = v.root.val
  | .neg => HasPoint m (mulSlot f) v.term
  | .diff => HasPoint m (loSlot r c) v.lo ∧ HasPoint m (buffer f) v.term.neg
  | .sum => HasPoint m (loSlot r c) v.lo ∧ HasPoint m (mulSlot f) v.term

def Produced (r : Request) (f : Stack) (c : Cursor) (t : Arm64.Memory) (v : Sample) : Site → Prop
  | .canonical => residue t (scalar f).base = v.root.val
  | .mul => HasPoint t (mulSlot f) v.term
  | .neg => HasPoint t (buffer f) v.term.neg
  | .diff => HasPoint t (hiSlot r c) (v.lo.add v.term.neg)
  | .sum => HasPoint t (buffer f) (v.lo.add v.term)

structure Applied (r : Request) (f : Stack) (c : Cursor) (op : Site) (m t : Arm64.Memory)
    (v : Sample) : Prop where
  result : Produced r f c t v op
  frame : Frame f (op.dest r f c) m t

#print axioms Layout.blocks
end Crypto.Kzg.G1Fft
