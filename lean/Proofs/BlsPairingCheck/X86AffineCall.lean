import Proofs.BlsPairingCheck.X86Coordinates
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.X86Carry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsMillerLoop.X86_64 (Returned)
open Crypto.HMACSHA256 (stackRegion)

variable {t : X86.Cpu} {l : Layout} {i k : Nat} {base : Word} {st : Stack} {p : Pair}

theorem returned_g1 [BlsG1Affine.X86_64.FeatureProfile] {c : BlsG1Affine.X86_64.Invocation base} (h : BlsG1Affine.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

theorem G1Args.effect [BlsG1Affine.X86_64.FeatureProfile] {call : BlsG1Affine.X86_64.Invocation base}
    (h : G1Args l i k call.cpu) (fits : st.fits) (room : 1208 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsG1Affine.X86_64.SerialResult call t) :
    Effect (l.g1Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g1Dest k) (stackRegion st.child 1208) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g1_stack] at frame
    exact congrArg (fun v => some (none, v)) (r.frame q frame outside)
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g1Dest hk).inside⟩

theorem returned_g2 [BlsG2Affine.X86_64.FeatureProfile] {c : BlsG2Affine.X86_64.Invocation base} (h : BlsG2Affine.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

theorem G2Args.effect [BlsG2Affine.X86_64.FeatureProfile] {call : BlsG2Affine.X86_64.Invocation base}
    (h : G2Args l i k call.cpu) (fits : st.fits) (room : 1512 ≤ st.depth)
    (v : Frame l st.full) (hk : k < 4)
    (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsG2Affine.X86_64.SerialResult call t) :
    Effect (l.g2Dest k) st.full (memory call.cpu) (memory t) ∧
    Impact l st (memory call.cpu) (memory t) := by
  have effect : Effect (l.g2Dest k) (stackRegion st.child 1512) (memory call.cpu) (memory t) := by
    intro q outside frame
    rw [← h.dest] at outside
    rw [← top,← g2_stack] at frame
    exact congrArg (fun v => some (none, v)) (r.frame q frame outside)
  exact ⟨effect.expand (fun _ z => z) (Stack.child_in fits room),
    effect.impact v fits room (v.g2Dest hk).inside⟩

#print axioms returned_g1
#print axioms G1Args.effect
#print axioms returned_g2
#print axioms G2Args.effect

end Crypto.BlsPairingCheck.X86_64
