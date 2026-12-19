import Proofs.BlsMillerLoop.X86Decision

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

open Crypto.BlsFp12CyclotomicPow.X86_64 (shiftExponent lowBit)
open Crypto.X25519.Invert.X86_64 (shift_data test_data)

theorem decision_replay (a : Active start auth b k s) (pos : s.rip = start.rip + 1167#64)
    (idx : Index i s) (hi : i ≤ 62) (value : s.mem.readSize .q (xAddr start.rip) = parameter)
    (read : ∀ j < 8, CanRead auth (xAddr start.rip + BitVec.ofNat 64 j)) :
    Path start auth s (decisionEvents start.rip) (decision s) := by
  let u := loadParam s
  let sh := X86.step shiftExponent u
  let test := X86.step lowBit sh
  have load := load_param start.rip pos a.live idx hi value
  have ok : u.ms = none := by unfold u;rw [load];exact a.live
  have pc : u.rip = start.rip + BitVec.ofNat 64 1177 := by unfold u;rw [load]
  have front := scalar_observations param_checked pos (param_grants pos read) ok a.placed
  have r1 := step_at (LinkedReplay.placed front a.placed) ok pc (by decide)
    (by decide +kernel) decision_checked.1 (.shift rfl)
    (show observed u shiftExponent = some [] from rfl) (by simp)
  obtain ⟨_,pc1,l1,_⟩ := shift_data u ok
  have p1 : sh.rip = start.rip + BitVec.ofNat 64 1180 := by
    rw [show sh.rip = u.rip + 3#64 from pc1,pc,BitVec.add_assoc];rfl
  have placed := LinkedReplay.placed r1 (LinkedReplay.placed front a.placed)
  have r2 := step_at placed l1 p1 (by decide) (by decide +kernel) decision_checked.2.1
    (.test rfl) (show observed sh lowBit = some [] from rfl) (by simp)
  obtain ⟨_,pc2,l2,_⟩ := test_data sh l1
  have p2 : test.rip = start.rip + BitVec.ofNat 64 1182 := by
    rw [show test.rip = sh.rip + 2#64 from pc2,p1,BitVec.add_assoc];rfl
  have r3 := step_at (LinkedReplay.placed r2 placed) l2 p2 (by decide) (by decide +kernel)
    decision_checked.2.2 (.branch .e 91#64 2 rfl)
    (show observed test skipMultiply = some [] from rfl) (by simp)
  have run : Path start auth s (loadTrace s ++
      [(u.rip,shiftExponent,[]),(sh.rip,lowBit,[]),(test.rip,skipMultiply,[])]) (decision s) :=
    .wrapper (front.append (r1.append (r2.append r3)))
  rw [load_trace _ pos a.live,pc,p1,p2] at run
  exact run

#print axioms decision_replay

end Crypto.BlsMillerLoop.X86_64
