import Proofs.KzgVerifyImpl.ARMMovePair
import Proofs.KzgVerifyImpl.Literal

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

theorem Progress.header_path (p : Entry l arg base a)
    (h : Progress l base a s writeOffset) :
    LinkedExecution (imageAt base) s (writeEvents (base + BitVec.ofNat 64 writeOffset) (stack a).body l.pairs) (updated s) := by
  have whereTo : writeDest s = l.pairs := h.regs.dest
  have f := h.effect p
  have grant : s.mem.canWrite (writeDest s) 8 = true := by
    rw [whereTo]
    exact (retained_write_all f.access l.pairs 8).trans p.header
  have run := write_linked (base := base) s h.pc h.regs.live (p.image _ f) grant
  rw [whereTo,h.pc,h.regs.stack] at run
  exact run

theorem At.publish (p : Entry l arg base a) (h : At l arg base a s .addQ) :
    At l arg base a (updated s) .count := by
  obtain ⟨r,pos,mem⟩ := h.path.regs.write (base := base) h.path.pc
  obtain ⟨u,d⟩ := AfterAddQ.place h.data p.space mem
  exact ⟨⟨r,pos,h.path.trail.trans u⟩,d⟩

theorem publish_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : At l arg base a s .addQ) (j : At l arg base b t .addQ) (same : a.sp = b.sp) :
    ∃ events u v, List.length events ≤ 2 ∧ LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      At l arg base a u .count ∧ At l arg base b v .count := by
  have left := Progress.header_path p h.path
  have right := Progress.header_path q j.path
  have eq : (stack a).body = (stack b).body := by simp only [stack,Stack.body,same]
  rw [eq] at left
  exact ⟨_,_,_,by exact Nat.le_refl _ ,left,right,h.publish p,j.publish q⟩

theorem At.copyProof (p : Entry l arg base a) (h : At l arg base a s .negH)
    (r : Moved l base a s t .key) : At l arg base a t .copy :=
  ⟨r.progress,(AfterNegH.place h.data p.space r.contents).2⟩

theorem copy_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : At l arg base a s .negH) (j : At l arg base b t .negH) (same : a.sp = b.sp) :
    ∃ events u v, List.length events ≤ 151 ∧ LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      At l arg base a u .copy ∧ At l arg base b v .copy := by
  obtain ⟨_,_,_,len,x,y,r,w⟩ := move_pair p q m n .key h.path j.path same
  exact ⟨_,_,_,len,x,y,h.copyProof p r,j.copyProof q w⟩

theorem At.generator (p : Entry l arg base a) (m : Materials l base a)
    (h : At l arg base a s .canonY) (r : Moved l base a s t .generator) {u : State}
    (w : Moved l base a t u .one) : At l arg base a u .genP := by
  have f := h.path.effect p
  have lit := m.literals.move m.xy.valid m.one.valid (m.xy.keep f) (m.one.keep f)
  have eq : toPtr l .one = l.p + 96#64 := by
    unfold toPtr Layout.p
    rw [BitVec.add_assoc]
    rfl
  have mem : memory u = BlsSkToPk.install (memory s) l.p (fromPtr l base .generator) (fromPtr l base .one) := by
    rw [w.contents,r.contents,resultMem,resultMem,eq]
    rfl
  have z : UnitTable l (fromPtr l base .one) := ⟨m.one.valid,m.one.work⟩
  exact ⟨w.progress,(AfterCanonY.place h.data p.space z lit mem).2⟩

theorem generator_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (h : At l arg base a s .canonY) (j : At l arg base b t .canonY) (same : a.sp = b.sp) :
    ∃ events u v, List.length events ≤ 302 ∧ LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      At l arg base a u .genP ∧ At l arg base b v .genP := by
  obtain ⟨e,_,_,len,x,y,r,w⟩ := move_pair p q m n .generator h.path j.path same
  obtain ⟨f,_,_,sz,x',y',r',w'⟩ := move_pair p q m n .one r.progress w.progress same
  exact ⟨e ++ f,_,_,by rw [List.length_append];omega,x.append x',y.append y',
    h.generator p m r r',j.generator q n w w'⟩

#print axioms Progress.header_path
#print axioms At.publish
#print axioms publish_pair
#print axioms At.copyProof
#print axioms copy_pair
#print axioms At.generator
#print axioms generator_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
