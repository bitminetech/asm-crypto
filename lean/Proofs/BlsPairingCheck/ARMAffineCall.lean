import Proofs.BlsPairingCheck.ARMCoordinates
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMCarry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsMillerLoop.ARM64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {t : Arm64.State} {l : Layout} {i k : Nat} {base : Word} {st : Stack} {p : Pair}

theorem returned_g1 {c : BlsG1Affine.ARM64.Invocation base} (h : BlsG1Affine.ARM64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.returns,h.abi.stack,h.live⟩

theorem G1Args.effect {call : BlsG1Affine.ARM64.Invocation base}
    (h : G1Args l i k call.cpu) (fits : st.fits) (room : 1280 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.sp = st.child)
    (r : BlsG1Affine.ARM64.SerialResult call t) :
    Effect (l.g1Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g1Dest k) (stackRegion st.child 1280) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g1_stack] at frame
    exact r.outside q outside frame
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g1Dest hk).inside⟩

theorem returned_g2 {c : BlsG2Affine.ARM64.Invocation base} (h : BlsG2Affine.ARM64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.abi.x18_to_x30 19 (by decide),h.abi.x18_to_x30 22 (by decide),h.abi.x18_to_x30 25 (by decide),
    h.abi.x18_to_x30 20 (by decide),h.abi.x18_to_x30 21 (by decide),h.abi.x18_to_x30 23 (by decide),
    h.abi.x18_to_x30 24 (by decide),h.abi.x18_to_x30 26 (by decide),h.abi.x18_to_x30 18 (by decide),
    h.abi.x18_to_x30 27 (by decide),h.abi.x18_to_x30 28 (by decide),h.abi.x18_to_x30 29 (by decide),
    h.abi.vectors,h.abi.fpsr,h.abi.threadPointer⟩,
    h.returns,h.abi.stack,h.live⟩

theorem G2Args.effect {call : BlsG2Affine.ARM64.Invocation base}
    (h : G2Args l i k call.cpu) (fits : st.fits) (room : 1552 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.sp = st.child)
    (r : BlsG2Affine.ARM64.SerialResult call t) :
    Effect (l.g2Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g2Dest k) (stackRegion st.child 1552) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g2_stack] at frame
    exact r.outside q outside frame
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g2Dest hk).inside⟩

#print axioms returned_g1
#print axioms G1Args.effect
#print axioms returned_g2
#print axioms G2Args.effect

end Crypto.BlsPairingCheck.ARM64
