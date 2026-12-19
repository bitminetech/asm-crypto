import Proofs.BlsPairingCheck.Changes
import Proofs.BlsMillerLoop.Dispatch

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsPairingCheck

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsMillerLoop (Within Unchanged Pairs Acc Stack aligned_plus)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

open Crypto.BlsMillerLoop (Dispatch record source row_inside source_inside)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (Fp12)

structure Impact (l : Layout) (st : Stack) (m n : Arm64.Memory) : Prop where
  keeps : Keeps l st.full m n
  saved : Unchanged m n st.localFrame

variable {l : Layout} {s : Region} {m n : Arm64.Memory} {i j k : Nat} {a : Word}

variable {st : Stack} {d : Region} {u : Arm64.Memory} {v : Frame l st.full}
  {xs : List Pair} {x : Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool} {f : Fp12}

theorem Impact.refl (l : Layout) (st : Stack) (m : Arm64.Memory) : Impact l st m m :=
  ⟨Keeps.refl _ _ _,Unchanged.refl _ _⟩

theorem Impact.trans (h : Impact l st m n) (g : Impact l st n u) : Impact l st m u :=
  ⟨h.keeps.trans g.keeps,h.saved.trans g.saved⟩

theorem Impact.input (h : Impact l st m n) (frame : Frame l st.full) (d : Input l m xs) :
    Input l n xs := d.keep frame (h.keeps.input frame)

theorem Effect.impact {len : Nat} (h : Effect d (stackRegion st.child len) m n)
    (frame : Frame l st.full) (fit : st.fits) (room : len ≤ st.depth)
    (out : Within d l.scratch) : Impact l st m n :=
  ⟨(h.expand out (Stack.child_in fit room)).keeps (fun _ y => y),
   h.unchanged (fun p hit => frame.scratchStack p ⟨Stack.local_in fit p hit.1,out p hit.2⟩)
     (Stack.child_local fit room)⟩

theorem Impact.dispatch (h : Dispatch st m n) (fit : st.fits) (l : Layout) : Impact l st m n :=
  ⟨fun p no => h p (fun slot => no (.inr (Stack.link_in fit p slot))),h.localFrame fit⟩

theorem dispatch_work (h : Dispatch st m n) (fit : st.fits) (frame : Frame l st.full) :
    Unchanged m n l.scratch :=
  fun p hit => h p (fun slot => frame.scratchStack p ⟨Stack.link_in fit p slot,hit⟩)

theorem dispatch_packed (h : Dispatch st m n) (fit : st.fits) (l : Layout) (k : Nat) :
    Packed l st.full k m n :=
  fun p _ no => h p (fun slot => no (Stack.link_in fit p slot))

theorem Scan.keep (h : Scan l answer xs m f ys) (frame : Frame l s)
    (work : Unchanged m n l.scratch) : Scan l answer xs n f ys := by
  have bound := frame.queue h.balance.size
  refine ⟨h.balance,h.acc.keep frame.acc (work.sub l.acc_in),h.entries.keep bound ?_⟩
  intro i hi
  exact work.sub (fun p hit => frame.queue_in h.balance.size p (row_inside bound hi (source_inside hit)))

theorem Scan.dispatch (h : Scan l answer xs m f ys) (d : Dispatch st m n) (fit : st.fits)
    (frame : Frame l st.full) : Scan l answer xs n f ys := h.keep frame (dispatch_work d fit frame)

theorem G2Result.dispatch (h : G2Result m (l.row k) x) (d : Dispatch st m n)
    (fit : st.fits) (frame : Frame l st.full) (hk : k < 4) : G2Result n (l.row k) x :=
  h.keep (frame.g2Dest hk).valid ((dispatch_work d fit frame).sub (frame.g2Dest hk).inside)

theorem Impact.loop {child : Stack} {len : Nat} (frame : Frame l st.full) (fit : st.fits)
    (room : len ≤ st.depth) (whereStack : child.full = stackRegion st.child len)
    (pos : 0 < k) (small : k ≤ 4) (h : BlsMillerLoop.Preserves (l.loop k) child m n) :
    Impact l st m n := by
  have inside : Within child.full st.full := by rw [whereStack];exact Stack.child_in fit room
  refine ⟨frame.loop_keep inside pos small h,?_⟩
  intro p localHit
  apply h p
  intro w
  have apart : ¬l.scratch.Contains p :=
    fun hit => frame.scratchStack p ⟨Stack.local_in fit p localHit,hit⟩
  rcases w.borrow (frame.loop_valid pos small) with q|a|b|c
  · exact apart (frame.queue_in small _ q)
  · exact apart (frame.temp_in _ a)
  · exact apart (frame.pool_in _ b)
  · rw [whereStack] at c
    exact Stack.child_local fit room p ⟨c,localHit⟩

#print axioms Impact.refl
#print axioms Impact.trans
#print axioms Impact.input
#print axioms Effect.impact
#print axioms Impact.dispatch
#print axioms dispatch_work
#print axioms dispatch_packed
#print axioms Scan.keep
#print axioms Scan.dispatch
#print axioms G2Result.dispatch
#print axioms Impact.loop

end Crypto.BlsPairingCheck
