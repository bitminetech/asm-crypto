import Proofs.KzgProofImpl.Headers
import Proofs.KzgG1Lincomb.Protect

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch Outside)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned frame_base_end)

variable {f g : Stack} {r : Request} {p : Address} {a : Region}

structure ChildFit (f g : Stack) : Prop where
  good : G1Lincomb.FrameFit g
  stack : g.low.toNat % 16 = 0
  area : Scratch f g.area

theorem Layout.fitStack (h : Layout r f) (offset : Nat)
    (top : g.top = f.low - BitVec.ofNat 64 offset)
    (size : g.bytes + offset ≤ f.child)
    (fits : g.saved ≤ g.caller)
    (aligned : (offset + g.caller) % 16 = 0) : ChildFit f g := by
  have room := h.good.low_room
  have enough := frame_base_end f.low offset (by omega)
  have ok : G1Lincomb.FrameFit g := ⟨by rw [top]; omega, fits⟩
  refine ⟨ok,?_,?_⟩
  · rw [Stack.low,top,BitVec.sub_sub,← BitVec.ofNat_add]
    exact stackRegion_aligned f.low (offset + g.caller) h.stack aligned
      (by unfold Stack.bytes at size;omega)
  · unfold Stack.area stackRegion
    rw [top,BitVec.sub_sub,← BitVec.ofNat_add,Nat.add_comm offset]
    exact h.good.slice (by omega) size


theorem Outside.frame {m n : Arm64.Memory} (h : BatchInverse.Outside f.callee m n) :
    ReturnFrame r f m n (fun _ => False) := ⟨fun q off _ => h q off⟩

theorem reserved {m n : Arm64.Memory} (l : Layout r f) (h : BatchInverse.Outside f.callee (reserve r m) n) :
    ReturnFrame r f m n r.space.Contains :=
  ⟨fun q off no => (h q off).trans ((reserve_frame l.valid m (f := f)).outside q off no)⟩

end Crypto.Kzg.ProofImpl
