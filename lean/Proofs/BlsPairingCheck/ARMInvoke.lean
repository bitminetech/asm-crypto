import Proofs.BlsPairingCheck.ARMReplay
import Proofs.BlsPairingCheck.ARMCall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.ARM64 (entered)

inductive Site where
  | g2 | g1 | miller | conj | mul | final

def Site.offset : Site → Nat
  | .g2 => 388
  | .g1 => 400
  | .miller => 448
  | .conj => 460
  | .mul => 476
  | .final => 536

def Site.beginAt : Site → Nat
  | .g2 => 368
  | .g1 => 392
  | .miller => 432
  | .conj => 452
  | .mul => 464
  | .final => 524

def Site.argBytes : Site → Nat
  | .g2 => 20
  | .g1 => 8
  | .miller => 16
  | .conj => 8
  | .mul => 12
  | .final => 12

def Site.args : Site → List Arm64.Instr
  | .g2 => g2Args
  | .g1 => g1Args
  | .miller => millerArgs
  | .conj => conjArgs
  | .mul => mulArgs
  | .final => mulArgs

def Site.delta : Site → Int
  | .g2 => arm64G2AffineDelta
  | .g1 => arm64G1AffineDelta
  | .miller => arm64MillerDelta
  | .conj => arm64ConjugateDelta
  | .mul => arm64MultiplyDelta
  | .final => arm64FinalDelta

def Site.branch (k : Site) := call k.offset k.delta
def Site.child (k : Site) (base : Word) (s : Arm64.State) :=
  entered base k.offset k.delta (runDecoded k.args s)

theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

theorem Site.pc {s t : Arm64.State} {base : Word} (k : Site)
    (start : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (prepared : t.pc = s.pc + BitVec.ofNat 64 k.argBytes) :
    t.pc = base + BitVec.ofNat 64 k.offset := by
  rw [prepared,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]

set_option maxHeartbeats 14000000 in
theorem Site.checked (k : Site) :
    checkStraightLine program k.beginAt k.args = true ∧
    decodeAt program k.offset = some k.branch ∧ k.offset < 2^64 := by
  cases k <;> decide +kernel

theorem Site.replay {s : Arm64.State} {base : Word} (k : Site)
    (load : (program base).CodeLoaded s.mem) (live : (runDecoded k.args s).status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 k.beginAt)
    (pos : (runDecoded k.args s).pc = s.pc + BitVec.ofNat 64 k.argBytes) :
    Path base s (decodedEvents k.args s ++ [instructionObservation k.branch (runDecoded k.args s)])
      (k.child base s) := by
  obtain ⟨check,atSite,fits⟩ := k.checked
  have ok := live
  have front := fragment_exact load check pc ok
  have h := k.pc pc pos
  have branch := wrapper_step h fits ok (front.keeps_code load) atSite (.call _) (by
    rw [Site.branch,transfer base k.offset k.delta _ h]
    exact ok)
  rw [Site.branch,transfer base k.offset k.delta _ h] at branch
  exact front.append branch

#print axioms Site.position
#print axioms Site.pc
#print axioms Site.checked
#print axioms Site.replay

end Crypto.BlsPairingCheck.ARM64
