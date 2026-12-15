import Proofs.BlsFinalExponentiation.ARMLane

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (element values isCanonical toFp12)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open EthLib.Cryptography.Bls (finalExponentiation)
open Arm64 (State)

variable {base sp : Word} {l : Layout} {s t : State} {st : Stage} {events : List InstructionObservation}

theorem complete_step (valid : l.Valid) (cursor : Cursor base sp l st.start s)
    (entry : Launch base l st (entered st s))
    (setup : LinkedExecution base s (observations st s) (entered st s))
    (mem : (entered st s).mem = s.mem) (stack : (entered st s).sp = s.sp)
    (run : LinkedExecution base (entered st s) events t)
    (stop : Returned l st.site (entered st s) t) :
    One (lane base sp l valid) st s t (observations st s ++ events) := by
  have path := setup.append run
  have effect : Effect l st.site s.mem t.mem := by rw [← mem]; exact stop.effect
  have frame : Frame l s t := by
    refine ⟨(entered_platform st s).trans stop.platform,?_⟩
    intro p held
    exact effect.outside p (fun hit => held (.inl hit))
      (fun hit => held (.inr ⟨st.site.dst,entry.inputs.mutable,hit⟩))
  have align : t.spAligned = true := by
    unfold State.spAligned
    rw [stop.stack,stack]
    exact cursor.aligned
  have after : Cursor base sp l st.next t :=
    ⟨stop.pc.trans entry.link,stop.live,stop.stack.trans (stack.trans cursor.stack),align,
      cursor.available,cursor.child,cursor.valid,stop.pointers,cursor.resources.advance path frame,
      fun _ => stop.status⟩
  exact ⟨path,after,frame,effect⟩

theorem step_pair (base sp : Word) (valid : l.Valid)
    (stride : st.start + argumentBytes st.site = st.call) (next : st.next = st.call + 4)
    (argsCode : checkStraightLine program st.start (arguments st.site) = true)
    (jump : decodeAt program st.call = some (call st.site st.call))
    (fits : st.next < 2^64) (aligned : st.next % 4 = 0) :
    PairStep (lane base sp l valid) (lane base sp l valid) st := by
  intro s t left right x y
  change Cursor base sp l st.start s at left
  change Cursor base sp l st.start t at right
  have limit : st.call < 2^64 := by omega
  obtain ⟨a,ax,am,ap⟩ := dispatch left.pointers left.live left.pc
    (left.resources.loaded .wrapper) limit stride next argsCode jump
  obtain ⟨b,bx,bm,bp⟩ := dispatch right.pointers right.live right.pc
    (right.resources.loaded .wrapper) limit stride next argsCode jump
  have one := left.launch x a ax am ap fits aligned
  have two := right.launch y b bx bm bp fits aligned
  have eqsp := left.stack.trans right.stack.symm
  have trace := observations_public st (left.pc.trans right.pc.symm) eqsp
  obtain ⟨u,v,e,count,p,q,hu,hv⟩ := launch_pair one two (ap.trans (eqsp.trans bp.symm))
  refine ⟨u,v,observations st s ++ e,?_,complete_step valid left one a am ap p hu,?_⟩
  · rw [List.length_append, observations_length]
    exact Nat.add_le_add (Nat.le_refl _) count
  · rw [trace]
    exact complete_step valid right two b bm bp q hv

def legal (st : Stage) := decide (st.next < 2^64 ∧ st.next % 4 = 0)

theorem checked_stages (base sp : Word) (valid : l.Valid) {start : Nat} {xs : List Stage}
    (code : checkStages start xs = true) (ok : xs.all legal = true) :
    Checked (lane base sp l valid) (lane base sp l valid) start xs 348 := by
  induction xs generalizing start with
  | nil =>
    simp only [checkStages,beq_iff_eq] at code
    subst start
    exact .endAt _
  | cons step rest ih =>
    simp only [checkStages,Bool.and_eq_true,beq_iff_eq] at code
    simp only [List.all_cons,Bool.and_eq_true,legal,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,stride⟩,next⟩,args⟩,jump⟩,tail⟩ := code
    exact .cons (step_pair base sp valid stride next args jump ok.1.1 ok.1.2) (ih tail ok.2)

theorem aligned_stages : stages.all legal = true := by decide +kernel

def bodyBound := (stages.map (machine 0#64).cost).sum

structure Complete (base sp : Word) (l : Layout) (s t : State) (events : List InstructionObservation) : Prop where
  path : LinkedExecution base s events t
  cursor : Cursor base sp l 348 t
  frame : Frame l s t
  result : values t.mem l.result = reference (element s.mem l.input)

theorem body_pair (left : Cursor base sp l 64 s) (right : Cursor base sp l 64 t)
    (x : isCanonical s.mem l.input) (y : isCanonical t.mem l.input) :
    ∃ u v events, events.length ≤ bodyBound ∧ Complete base sp l s u events ∧ Complete base sp l t v events := by
  have valid := left.resources.valid
  have code := checked_stages base sp valid fragments.2.2.2.2.2.1 aligned_stages
  have schedule (q : State) : Schedule (initial (toFp12 (element q.mem l.input))) (stages.map Stage.site)
      (finalExponentiation (toFp12 (element q.mem l.input))) := by
    rw [plan_sites]
    exact plan_correct _
  obtain ⟨u,v,e,count,h,k⟩ := stages_pair (s := s) (t := t) code left right
    (initial_holds l _ x) (initial_holds l _ y) (schedule s) (schedule t)
  exact ⟨u,v,e,count,⟨h.path,h.live,h.frame,h.result⟩,⟨k.path,k.live,k.frame,k.result⟩⟩

end Crypto.BlsFinalExponentiation.ARM64
