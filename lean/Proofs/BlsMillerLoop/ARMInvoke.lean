import Proofs.BlsMillerLoop.ARMSites

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

open Crypto.BlsMillerLoop.Image

inductive Site where
  | square | double | addition | doubleLine | addLine

def Site.offset : Site → Nat
  | .square => 420
  | .double => 468
  | .addition => 560
  | .doubleLine => 484
  | .addLine => 576

def Site.beginAt : Site → Nat
  | .square => 412
  | .double => 456
  | .addition => 544
  | .doubleLine => 472
  | .addLine => 564

def Site.argBytes : Site → Nat
  | .square => 8
  | .double => 12
  | .addition => 16
  | .doubleLine => 12
  | .addLine => 12

def Site.delta : Site → Int
  | .square => arm64SquareDelta
  | .double => arm64DoubleDelta
  | .addition => arm64AddDelta
  | .doubleLine => arm64MulLineDelta
  | .addLine => arm64MulLineDelta

def Site.args : Site → List Instr
  | .square => squareArgs
  | .double => stepArgs false
  | .addition => stepArgs true
  | .doubleLine => mulArgs
  | .addLine => mulArgs

def Site.branch (k : Site) := call k.offset k.delta
def Site.child (k : Site) (base : Word) (s : Arm64.State) :=
  entered base k.offset k.delta (runDecoded k.args s)

theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

theorem Site.pc {s t : Arm64.State} {base : Word} (k : Site)
    (start : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (prepared : Prepared s t (BitVec.ofNat 64 k.argBytes)) :
    t.pc = base + BitVec.ofNat 64 k.offset := by
  rw [prepared.pc,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]

theorem Site.checked (k : Site) :
    checkStraightLine program k.beginAt k.args = true ∧
    decodeAt program k.offset = some k.branch ∧ k.offset < 2^64 := by
  cases k <;> decide +kernel

theorem Site.replay {s : Arm64.State} {base : Word} (k : Site)
    (load : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (p : Prepared s (runDecoded k.args s) (BitVec.ofNat 64 k.argBytes)) :
    Path base s (decodedEvents k.args s ++ [instructionObservation k.branch (runDecoded k.args s)])
      (k.child base s) := by
  obtain ⟨check,atSite,fits⟩ := k.checked
  have ok := p.live.trans live
  have front := fragment_exact load check pc ok
  have h := k.pc pc p
  have branch := wrapper_step h fits ok (front.keeps_code load) atSite (.call _) (by
    rw [Site.branch,call_effect base k.offset k.delta _ h]
    exact ok)
  rw [Site.branch,call_effect base k.offset k.delta _ h] at branch
  exact front.append branch

#print axioms Site.position
#print axioms Site.pc
#print axioms Site.checked
#print axioms Site.replay

end Crypto.BlsMillerLoop.ARM64
