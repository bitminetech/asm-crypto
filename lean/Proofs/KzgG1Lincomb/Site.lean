import Proofs.KzgG1Lincomb.Memory

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
namespace Crypto.Kzg.G1Lincomb
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Outside flip_disjoint residue scalar_same slot)
open Crypto.Kzg.G1Fft (HasPoint same_point scalar_result Frame pointSlot)
open Crypto.BlsG1Double (readPoint pointValue decode coordinates onCurve)
open EthLib.Cryptography.Bls (Fr G1 Fp)
open EthLib.Base.ByteOrder (toLE)
variable {r : Request} {f : Stack} {m t u : Arm64.Memory} {i j k d : Nat} {a b : Region}

inductive Site where
  | canonical | bucket | running | sum | total | twice
  deriving DecidableEq

structure Cursor where
  k : Nat
  j : Nat
  d : Nat

def Cursor.Valid (c : Cursor) (n : Nat) : Site → Prop
  | .canonical => c.j < n
  | .bucket => c.j < n ∧ 0 < c.d ∧ c.d < 256
  | .running | .sum => 0 < c.d ∧ c.d < 256
  | .total | .twice => True

def factor (r : Request) (c : Cursor) := slot r.table c.j
def scalar (r : Request) (c : Cursor) := r.converted c.j

namespace Site

def index (c : Cursor) : Site → Nat
  | .canonical => c.j
  | .bucket => c.d
  | .running => 256
  | .sum => 257
  | .total | .twice => 0

def first (r : Request) (_f : Stack) (c : Cursor) (op : Site) : Region :=
  if op = .canonical then factor r c else r.place (op.index c)

def second (r : Request) (_f : Stack) (c : Cursor) : Site → Region
  | .canonical => factor r c
  | .bucket => pointSlot r.data c.j
  | .running => r.place c.d
  | .sum => r.place 256
  | .total => r.place 257
  | .twice => r.place 0

def dest (r : Request) (_f : Stack) (c : Cursor) (op : Site) : Region :=
  if op = .canonical then scalar r c else r.temp

def arg1 (r : Request) (f : Stack) (c : Cursor) (op : Site) :=
  if op = .canonical then (scalar r c).base else (op.second r f c).base

def width (op : Site) := if op = .canonical then 32 else 144
abbrev rightWidth := width

end Site

def Addition (op : Site) := op ≠ .canonical

structure Operands (r : Request) (f : Stack) (c : Cursor) (op : Site) : Prop where
  x : Block r f (op.first r f c) op.width
  y : Block r f (op.second r f c) op.rightWidth
  z : Dest r f (op.dest r f c) op.width
  first : (op.dest r f c).Disjoint (op.first r f c)
  second : (op.dest r f c).Disjoint (op.second r f c)

variable {c : Cursor} {op : Site}

theorem Enough.blocks (l : Enough r f) (hc : c.Valid r.n op) : Operands r f c op := by
  have b0 := l.output
  have b1 := l.place (by decide : 256 < 258)
  have b2 := l.place (by decide : 257 < 258)
  have s0 := l.temp_place (by decide : 0 < 258)
  have s1 := l.temp_place (by decide : 256 < 258)
  have s2 := l.temp_place (by decide : 257 < 258)
  cases op with
  | canonical =>
    exact ⟨l.scalar hc,l.scalar hc,l.converted hc,l.converted_input hc,l.converted_input hc⟩
  | bucket =>
    change c.j < r.n ∧ 0 < c.d ∧ c.d < 256 at hc
    have hd : c.d < 258 := by omega
    exact ⟨(l.place hd).toBlock,l.input hc.1,l.temp,l.temp_place hd,l.temp_input hc.1⟩
  | running =>
    change 0 < c.d ∧ c.d < 256 at hc
    have hd : c.d < 258 := by omega
    exact ⟨b1.toBlock,(l.place hd).toBlock,l.temp,s1,l.temp_place hd⟩
  | sum => exact ⟨b2.toBlock,b1.toBlock,l.temp,s2,s1⟩
  | total => exact ⟨b0.toBlock,b2.toBlock,l.temp,s0,s2⟩
  | twice => exact ⟨b0.toBlock,b0.toBlock,l.temp,s0,s0⟩

def PointInput (m : Arm64.Memory) (a : Region) :=
  Crypto.BlsG1Neg.Valid (readPoint m a.base) ∧ onCurve (decode (readPoint m a.base))

theorem point_input {x : Point} (h : HasPoint m a x) : PointInput m a :=
  ⟨h.canonical,by rw [h.value];exact h.curve⟩

def ChildInputs (r : Request) (f : Stack) (c : Cursor) (m : Arm64.Memory) (op : Site) : Prop :=
  if op = .canonical then residue m (factor r c).base < Crypto.Kzg.FrSub.modulus
  else PointInput m (op.first r f c) ∧ PointInput m (op.second r f c)

def ChildResult (r : Request) (f : Stack) (c : Cursor) (m t : Arm64.Memory) (op : Site) : Prop :=
  if op = .canonical then toLE 32 (residue t (scalar r c).base) =
    Crypto.Kzg.FrCanonical.referenceBytes (toLE 32 (residue m (factor r c).base))
  else pointValue t r.temp.base = Crypto.BlsG1Add.reference (readPoint m (op.first r f c).base)
    (readPoint m (op.second r f c).base)

theorem added (h : Addition op) {p q : Point} (l : HasPoint m (op.first r f c) p)
    (right : HasPoint m (op.second r f c) q) (result : ChildResult r f c m t op) :
    HasPoint t r.temp (p.add q) := by
  rw [ChildResult,if_neg h,Crypto.BlsG1Add.reference,l.value,right.value] at result
  exact HasPoint.from_value result (Crypto.BlsG1Add.add_on_curve _ _ l.curve right.curve)

#print axioms Enough.blocks
#print axioms added
end Crypto.Kzg.G1Lincomb
