import Proofs.Secp256k1LiftX.ARMCallTrace

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
def powerBound : Nat := 120359

open Crypto.Secp256k1.PointAdd.ARM64 (fieldCode)
def callBound (i : CallIndex) : Nat :=
  (callArguments i).length + 1 + match (plan i).op with
    | .field op => (fieldCode op).length
    | .power => powerBound

def rootBound := ([0,1,2,3,4,5].map callBound).sum

theorem CallEvents.bound {base : BitVec 64} {s : State} {i events}
    (h : CallEvents base s i events) : events.length ≤ callBound i := by
  obtain ⟨u,v,_,_,_,_,_,_,body,rfl⟩ := h
  cases body with
  | field op kind _ =>
    simp [callBound,kind,entryTrace,fieldTrace,decodedEvents_length]
    omega
  | power c index _ _ =>
    subst i
    have kind : (plan 4).op = .power := rfl
    have child := c.trace_bound
    simp only [callBound,kind,entryTrace,decodedEvents_length,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    exact Nat.add_le_add_left child _

theorem CallList.bound {base : BitVec 64} {s : State} {indices events}
    (h : CallList base s indices events) : events.length ≤ (indices.map callBound).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head _ ih =>
    rw [List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add head.bound ih

end Crypto.Secp256k1.LiftX.ARM64
