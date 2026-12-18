import Proofs.BlsHashToG2Point.Room

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (Fp2 G1 G2)
open EthLib.Cryptography.Bls.HashToCurve
open Crypto.BlsFp6Mul (fromFp2 toFp2)

open Crypto.Baseline (Address Region)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsClearCofactor (Slot locations)
open Crypto.HMACSHA256 (stackRegion)

def Layout.slot (l : Layout) (i : Slot) :=
  pointRegion (locations (l.addr .sum) (l.addr .clear) l.point i)

def Layout.buffer (l : Layout) (p : Address) :=
  l.work.Contains p ∨ (pointRegion l.point).Contains p

variable {l : Layout} {p sp : Address} {d : Nat}

theorem Layout.Valid.in_buffer (h : l.Valid) (i : Slot) (hit : (l.slot i).Contains p) :
    l.buffer p := by
  by_cases input : i = .input
  · subst i
    exact .inl (h.inside .sum _ hit)
  by_cases result : i = .result
  · subst i
    exact .inr hit
  exact .inl (h.inside .clear _ (Slot.inside h.cofactor.scratch input result p hit))

theorem Room.no_buffer (h : Room l sp d) (hit : (stackRegion sp d).Contains p) : ¬ l.buffer p :=
  fun x => x.elim (fun b => h.work p ⟨hit,b⟩) (fun b => h.point p ⟨hit,b⟩)

theorem Room.clear_slot (h : Room l sp d) (i : Slot) :
    (stackRegion sp d).Disjoint (l.slot i) :=
  fun _ both => h.no_buffer both.1 (h.valid.in_buffer i both.2)

#print axioms Layout.Valid.in_buffer
#print axioms Room.no_buffer
#print axioms Room.clear_slot

end Crypto.BlsHashToG2Point
