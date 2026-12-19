import Proofs.BlsPairingCheck.X86Coordinates
import Proofs.BlsPairingCheck.Changes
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
    (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsG1Affine.X86_64.SerialResult call t) :
    Effect (l.g1Dest k) st.full (memory call.cpu) (memory t) := by
  have child : Within (BlsG1Affine.X86_64.frame call.cpu) st.full := by
    rw [g1_stack,top]
    exact Stack.child_in fits room
  intro q outside no
  have frame := fun hit => no (child q hit)
  rw [← h.dest] at outside
  exact congrArg (fun v => some (none, v)) (r.frame q frame outside)

theorem returned_g2 [BlsG2Affine.X86_64.FeatureProfile] {c : BlsG2Affine.X86_64.Invocation base} (h : BlsG2Affine.X86_64.SerialResult c t) : Returned c.cpu t :=
  ⟨⟨h.saved 0,h.saved 3,h.saved 5,
    h.saved 1,h.saved 2,h.saved 4⟩,
    h.returns,h.stack,h.live⟩

theorem G2Args.effect [BlsG2Affine.X86_64.FeatureProfile] {call : BlsG2Affine.X86_64.Invocation base}
    (h : G2Args l i k call.cpu) (fits : st.fits) (room : 1512 ≤ st.depth)
    (top : call.cpu.regs.get .rsp = st.child)
    (r : BlsG2Affine.X86_64.SerialResult call t) :
    Effect (l.g2Dest k) st.full (memory call.cpu) (memory t) := by
  have child : Within (BlsG2Affine.X86_64.frame call.cpu) st.full := by
    rw [g2_stack,top]
    exact Stack.child_in fits room
  intro q outside no
  have frame := fun hit => no (child q hit)
  rw [← h.dest] at outside
  exact congrArg (fun v => some (none, v)) (r.frame q frame outside)

#print axioms returned_g1
#print axioms G1Args.effect
#print axioms returned_g2
#print axioms G2Args.effect

end Crypto.BlsPairingCheck.X86_64
