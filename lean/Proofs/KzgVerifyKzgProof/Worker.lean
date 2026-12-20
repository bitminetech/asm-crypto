import Proofs.KzgVerifyKzgProof.Ready
import Proofs.KzgVerifyKzgProof.Answer

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged flip)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsCoreVerifyPoint (Child)
open Crypto.HMACSHA256 (stackRegion disjoint_subsets)
open Crypto.Kzg.VerifyImpl (Slot)
open EthLib.Cryptography.Bls (Fp G1 G2 Fr)
open EthLib.Cryptography.Kzg (validateKzgG1Point bytesToBlsField)
variable {l : Layout} {v : Input} {k child : Stack} {m n u : Arm64.Memory}
  {a : Slot} {d : Nat} {c p : G1 Fp} {z y : Fr} {r : Address}


def Decoded (v : Input) (arg : VerifyImpl.Input) : Prop :=
  ∃ c z y p, validateKzgG1Point v.commitment = .ok c ∧ bytesToBlsField v.z = .ok z ∧
    bytesToBlsField v.y = .ok y ∧ validateKzgG1Point v.proof = .ok p ∧ arg = check v c z y p

theorem Ready.worker (h : Ready l v m .verify) (data : Data l v m) :
    ∃ arg, Decoded v arg ∧ VerifyImpl.Operands l.worker m arg := by
  obtain ⟨c,z,y,p,hc,hz,hy,hp,inputs⟩ := h.operands data
  exact ⟨_,⟨c,z,y,p,hc,hz,hy,hp,rfl⟩,inputs⟩

theorem Space.nested (s : Space l v k) (ok : required ≤ v.capacity)
    (pos : child.sp = k.child) (bound : child.size ≤ k.depth) : VerifyImpl.Space l.worker child := by
  have outer := s.outer ok
  have inside : Within child.full k.full := by
    unfold Stack.full
    rw [pos]
    exact Stack.child_in s.room bound
  refine ⟨outer.layout,?_,fun p h => outer.key p ⟨inside p h.1,h.2⟩,
    fun p h => outer.state p ⟨inside p h.1,h.2⟩,fun p h => outer.out p ⟨inside p h.1,h.2⟩⟩
  rw [Stack.fits,pos]
  exact bound.trans (Stack.available s.room)

theorem Trail.checked {arg : VerifyImpl.Input} (trail : Trail l v k m n) (s : Space l v k)
    (ok : required ≤ v.capacity) (dec : Decoded v arg) (pos : child.sp = k.child)
    (bound : child.size ≤ k.depth) (run : VerifyImpl.Effect l.worker child n u)
    (value : VerifyImpl.Result l.worker u arg) :
    Answer l v k m u 0 ∧ Unchanged n u k.localFrame := by
  obtain ⟨c,z,y,p,hc,hz,hy,hp,rfl⟩ := dec
  obtain ⟨effect,saved⟩ := Effect.final s ok pos bound run
  exact ⟨(trail.toEffect.trans effect).accept ok hc hz hy hp value,saved⟩

#print axioms Ready.worker
#print axioms Space.nested
#print axioms Trail.checked

end Crypto.Kzg.VerifyKzgProof
