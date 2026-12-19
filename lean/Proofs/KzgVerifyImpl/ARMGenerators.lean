import Proofs.KzgVerifyImpl.ARMFill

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

open Crypto.HMACSHA256.ARM64 (writeWords)

theorem At.genH (p : Entry l arg base a) (m : Materials l base a)
    (h : At l arg base a s .addP) (r : Moved l base a s t .h) {u v : State}
    (w : Moved l base a t u .realH) (z : Filled l base a u v false) :
    At l arg base a v .genH := by
  have f := h.path.effect p
  have lit := m.twistValues.move m.twist.valid m.one.valid (m.twist.keep f) (m.one.keep f)
  have eq : toPtr l .realH = l.h + 192#64 := by
    unfold toPtr Layout.h
    rw [BitVec.add_assoc]
    rfl
  have last : l.pairs + padOffset false = l.h + 240#64 := by
    unfold Layout.h
    rw [BitVec.add_assoc]
    rfl
  have mem : memory v = install (memory s) l.h (fromPtr l base .h) (fromPtr l base .one) := by
    rw [z.mem,last,w.contents,r.contents,resultMem,resultMem,eq]
    rfl
  have table : UnitTable l (fromPtr l base .one) := ⟨m.one.valid,m.one.work⟩
  obtain ⟨change,d⟩ := AfterAddP.place h.data p.space table lit mem
  exact ⟨⟨z.regs,z.pc,h.path.trail.trans change⟩,d⟩

theorem genH_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (g : PadRights l a) (k : PadRights l b)
    (h : At l arg base a s .addP) (j : At l arg base b t .addP) (same : a.sp = b.sp) :
    ∃ events u v, List.length events ≤ 328 ∧ LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      At l arg base a u .genH ∧ At l arg base b v .genH := by
  obtain ⟨e,_,_,len,x,y,r,w⟩ := move_pair p q m n .h h.path j.path same
  obtain ⟨f,_,_,sz,x',y',r',w'⟩ := move_pair p q m n .realH r.progress w.progress same
  obtain ⟨u,bound,left,right⟩ := fill_pair p q g k false r'.progress w'.progress same
  have A := Progress.fill p g (second := false) r'.progress
  have B := Progress.fill q k (second := false) w'.progress
  exact ⟨e ++ f ++ u,_,_,by rw [List.length_append,List.length_append];omega,
    (x.append x').append left,(y.append y').append right,h.genH p m r r' A,j.genH q n w w' B⟩

theorem At.genQ (p : Entry l arg base a) (m : Materials l base a)
    (h : At l arg base a s .canonZ) (r : Moved l base a s t .q) {u v : State}
    (w : Moved l base a t u .realQ) (z : Filled l base a u v true) :
    At l arg base a v .genQ := by
  have f := h.path.effect p
  have lit := m.twistValues.move m.twist.valid m.one.valid (m.twist.keep f) (m.one.keep f)
  have eq : toPtr l .realQ = l.q + 192#64 := by
    unfold toPtr Layout.q
    rw [BitVec.add_assoc]
    rfl
  have last : l.pairs + padOffset true = l.q + 240#64 := by
    unfold Layout.q
    rw [BitVec.add_assoc]
    rfl
  have mem : memory v = install (memory s) l.q (fromPtr l base .h) (fromPtr l base .one) := by
    rw [z.mem,last,w.contents,r.contents,resultMem,resultMem,eq]
    rfl
  have table : UnitTable l (fromPtr l base .one) := ⟨m.one.valid,m.one.work⟩
  obtain ⟨change,d⟩ := AfterCanonZ.place h.data p.space table lit mem
  exact ⟨⟨z.regs,z.pc,h.path.trail.trans change⟩,d⟩

theorem genQ_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (m : Materials l base a) (n : Materials l base b)
    (g : PadRights l a) (k : PadRights l b)
    (h : At l arg base a s .canonZ) (j : At l arg base b t .canonZ) (same : a.sp = b.sp) :
    ∃ events u v, List.length events ≤ 328 ∧ LinkedExecution (imageAt base) s events u ∧ LinkedExecution (imageAt base) t events v ∧
      At l arg base a u .genQ ∧ At l arg base b v .genQ := by
  obtain ⟨e,_,_,len,x,y,r,w⟩ := move_pair p q m n .q h.path j.path same
  obtain ⟨f,_,_,sz,x',y',r',w'⟩ := move_pair p q m n .realQ r.progress w.progress same
  obtain ⟨u,bound,left,right⟩ := fill_pair p q g k true r'.progress w'.progress same
  have A := Progress.fill p g (second := true) r'.progress
  have B := Progress.fill q k (second := true) w'.progress
  exact ⟨e ++ f ++ u,_,_,by rw [List.length_append,List.length_append];omega,
    (x.append x').append left,(y.append y').append right,h.genQ p m r r' A,j.genQ q n w w' B⟩

#print axioms At.genH
#print axioms genH_pair
#print axioms At.genQ
#print axioms genQ_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
