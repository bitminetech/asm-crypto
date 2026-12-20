import Proofs.KzgVerifyBlobKzgProof.Inputs
import Proofs.KzgVerifyImpl.Decision

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProof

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

structure Effect (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  frame : ∀ p, ¬k.full.Contains p → ¬(l.scratch v).Contains p → ¬l.out.Contains p →
    n.cells p = m.cells p
  header : Unchanged m n l.header
  small : v.capacity < required → Unchanged m n (l.scratch v)

structure Trail (l : Layout) (v : Input) (k : Stack) (m n : Arm64.Memory) : Prop
    extends Effect l v k m n where
  valid : Unchanged m n l.out

theorem Trail.refl (l : Layout) (v : Input) (k : Stack) (m : Arm64.Memory) : Trail l v k m m :=
  ⟨⟨.refl _,fun _ _ _ _ => rfl,.refl _ _,fun _ => .refl _ _⟩,.refl _ _⟩

theorem Effect.trans (h : Effect l v k m n) (j : Effect l v k n u) : Effect l v k m u :=
  ⟨h.access.trans j.access,fun p x y z => (j.frame p x y z).trans (h.frame p x y z),
    h.header.trans j.header,fun bad => (h.small bad).trans (j.small bad)⟩

theorem Trail.trans (h : Trail l v k m n) (j : Trail l v k n u) : Trail l v k m u :=
  ⟨h.toEffect.trans j.toEffect,h.valid.trans j.valid⟩

theorem Effect.data (h : Effect l v k m n) (s : Space l v k) (old : Data l v m) : Data l v n :=
  old.keep s.valid fun i p hit => h.frame p (fun x => s.inputs i p ⟨x,hit⟩)
    (fun x => s.valid.stable i p ⟨hit,x⟩) (fun x => s.valid.output i p ⟨hit,x⟩)

theorem Trail.stack (s : Space l v k) (acc : Retained m n)
    (outside : ∀ p, ¬k.full.Contains p → n.cells p = m.cells p) : Trail l v k m n := by
  have work : Unchanged m n (l.scratch v) :=
    fun p hit => outside p fun x => s.scratch p ⟨x,hit⟩
  exact ⟨⟨acc,fun p st _ _ => outside p st,work.sub s.valid.header_in,fun _ => work⟩,
    fun p hit => outside p fun x => s.out p ⟨x,hit⟩⟩

theorem Space.outer (s : Space l v k) (ok : required ≤ v.capacity) : VerifyImpl.Space l.worker k :=
  ⟨s.valid.worker ok,s.room,disjoint_subsets (s.inputs .settings) (fun _ x => x) s.valid.key_in,
    disjoint_subsets s.scratch (fun _ x => x) (s.valid.area_in ok),s.out⟩

theorem Effect.worker (s : Space l v k) (ok : required ≤ v.capacity)
    (e : VerifyImpl.Effect l.worker k m n) : Effect l v k m n :=
  ⟨e.access,fun p st area out => e.frame p (fun h => area (s.valid.area_in ok p h)) out st,
    fun p h => e.frame p (fun w => s.valid.header_area ok p ⟨h,w⟩)
      (fun x => s.valid.disjoint p ⟨s.valid.header_in p h,x⟩)
      (fun x => s.scratch p ⟨x,s.valid.header_in p h⟩),
    fun bad => (Nat.not_lt.mpr ok bad).elim⟩

theorem Trail.decode (s : Space l v k) (ok : required ≤ v.capacity)
    (run : Child k d (l.worker.slot a) m n) :
    Trail l v k m n ∧ VerifyImpl.Update l.worker k a m n := by
  have patch := VerifyImpl.Update.child (a := a) (s.outer ok) run (fun _ h => h)
  refine ⟨⟨.worker s ok patch.toEffect,?_⟩,patch⟩
  exact run.keeps s.room s.out (fun p h => s.valid.disjoint p
    ⟨s.valid.area_in ok p ((s.valid.worker ok).inside a p h.1),h.2⟩)

theorem Effect.final (s : Space l v k) (ok : required ≤ v.capacity)
    (pos : child.sp = k.child) (bound : child.size ≤ k.depth)
    (run : VerifyImpl.Effect l.worker child m n) : Effect l v k m n ∧ Unchanged m n k.localFrame := by
  have inside : Within child.full k.full := by
    unfold Stack.full
    rw [pos]
    exact Stack.child_in s.room bound
  refine ⟨.worker s ok ⟨run.access,fun p x y z => run.frame p x y (fun u => z (inside p u))⟩,?_⟩
  intro p h
  have st := Stack.local_in s.room p h
  apply run.frame p (fun x => s.scratch p ⟨st,s.valid.area_in ok p x⟩) (fun x => s.out p ⟨st,x⟩)
  unfold Stack.full
  rw [pos]
  exact fun x => Stack.child_local s.room bound p ⟨x,h⟩

#print axioms Trail.refl
#print axioms Effect.trans
#print axioms Trail.trans
#print axioms Effect.data
#print axioms Trail.stack
#print axioms Space.outer
#print axioms Effect.worker
#print axioms Trail.decode
#print axioms Effect.final

end Crypto.Kzg.VerifyBlobKzgProof
