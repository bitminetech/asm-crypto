import Proofs.BlsFastAggregateVerifyCached.Local
import Proofs.BlsAggregateKeys.Memory

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsAggregateKeys (install literal installed)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open EthLib.Cryptography.Bls.Signatures (DST)
open EthLib.Cryptography.Bls (Fp G1)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory} {off : Nat}

theorem Space.point_valid (h : Space l k msg dst) : (pointRegion k.body).Valid := by
  have v := h.local_valid
  have r := h.localRoom
  change k.body.toNat + k.own ≤ 2^64 at v
  change k.body.toNat + 144 ≤ 2^64
  omega

theorem Local.field (h : Space l k msg dst) (w : Nat → Address)
    (fits : off + 48 ≤ 144) :
    Local k 144 m (writeWords m (k.body + BitVec.ofNat 64 off) w 6) := by
  have valid : (chunk k 144).Valid := h.point_valid
  have r : Retained m (writeWords m (k.body + BitVec.ofNat 64 off) w 6) := by
    generalize (6 : Nat) = count
    induction count with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (.store _ _ _)
  exact ⟨r,fun p hp => writeWords_outside _ _ _ _ p
    (caller_outside_delta _ (regionSlice_valid _ _ _ valid fits) p
      (fun y => hp (regionSlice_inside _ _ _ valid fits p y)))⟩

theorem Space.installs (h : Space l k msg dst) (one : Address) (m : Arm64.Memory) :
    Local k 144 m (install m k.body one) := by
  have x : Local k 144 m (copyWords m k.body one 6) := by
    have w := Local.field (off := 0) (m := m) h (fun i =>
      m.read64 (one + BitVec.ofNat 64 (8 * i))) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at w
    exact w
  exact (x.trans (Local.field (off := 48) h (fun i => (copyWords m k.body one 6).read64
    (one + BitVec.ofNat 64 (8 * i))) (by decide))).trans
    (Local.field (off := 96) h (fun _ => 0) (by decide))

theorem Space.infinity (h : Space l k msg dst) {one : Address}
    (v : (fieldRegion one).Valid) (sep : k.full.Disjoint (fieldRegion one))
    (lit : literal m one) :
    pointValue (install m k.body one) k.body = coordinates (G1.zero : G1 Fp) :=
  installed h.point_valid v (fun p hit => sep p
    ⟨Stack.local_in h.room p (h.point_in p hit.1),hit.2⟩) lit

#print axioms Space.point_valid
#print axioms Local.field
#print axioms Space.installs
#print axioms Space.infinity

end Crypto.BlsFastAggregateVerifyCached
