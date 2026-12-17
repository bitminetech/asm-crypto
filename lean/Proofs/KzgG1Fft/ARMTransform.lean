import Proofs.KzgG1Fft.ARMBeginning

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)


namespace Joint
variable (j : Joint) (b : Bool) {s t : State} {S T : States}

theorem sessionReady (h : Ready (j.ctx b) s) : j.session.Ready b s := by
  constructor
  · rw [j.base_eq b]
    exact h.code

  · rw [j.req_eq b,j.frame_eq b]
    exact h.read
  · rw [j.req_eq b,j.frame_eq b]
    exact h.write

theorem beginStage (h : StageEntry (j.ctx b) s) :
    j.session.Parent b s (decodedEvents start s) (runDecoded start s) ∧
    j.session.At b (runDecoded start s) (.phase (.guard 0 (j.session.req.n/2))) ∧
    Reversed j.session.req.state (view (j.session.entry b)) (view (runDecoded start s)) j.session.req.k := by
  have active : j.session.Active b s := by
    refine ⟨j.sessionReady b h.ready,?_,?_⟩
    · rw [j.req_eq b,j.frame_eq b]
      exact h.intact
    · rw [j.frame_eq b]
      exact h.saved
  obtain ⟨m,e⟩ := h.beginning
  have pc : s.pc = j.session.base + 56#64 := by rw [j.base_eq b,h.pc]
  have run := active.ready.path fragments.startOK pc m.regs.live
  refine ⟨run,⟨active.same run e,?_⟩,?_⟩
  · rw [j.req_eq b,j.frame_eq b,j.base_eq b]
    exact m
  · rw [j.req_eq b]
    unfold view
    rw [e]
    exact h.rev

variable (a : Session.Family j.session)

theorem restart (h : ∀ b, StageEntry (j.ctx b) (S b)) :
    ∃ T es, a.model.path S es T ∧ es.length ≤ 3 ∧
    (∀ b, j.session.At b (T b) (.phase (.guard 0 (j.session.req.n/2)))) ∧
    ∀ b, Reversed j.session.req.state (view (j.session.entry b)) (view (T b)) j.session.req.k := by
  have pc : (S false).pc = (S true).pc := by rw [(h false).pc,(h true).pc,j.same.base]
  have stack : (S false).sp = (S true).sp := by rw [(h false).stack,(h true).stack,j.same.stack]
  have eq := start_public pc stack
  let U : States := fun b => runDecoded start (S b)
  have p (b : Bool) := j.beginStage b (h b)
  exact ⟨U,_,a.route (S := S) (T := U) (events := fun b => decodedEvents start (S b))
    (fun b => (p b).1) eq.1,by rw [eq.2] <;> decide,fun b => (p b).2.1,fun b => (p b).2.2⟩

theorem close (h : ∀ b, Answer (j.ctx b) (S b)) :
    ∃ T es, a.model.path S es T ∧ es.length ≤ 16 ∧ ∀ b, Result (j.ctx b) (T b) := by
  have eq := exit_public j.same (h false) (h true) (j.link false) (j.link true) j.ret
  let U : States := fun b => exitState (S b)
  exact ⟨U,_,a.route (S := S) (T := U) (events := fun b => decodedEvents leave (S b))
    (fun b => j.parent b ((h b).exit_path (j.link b))) eq.1,eq.2,fun b => (h b).result (j.link b)⟩

theorem transform (cs : a.Callees) (h : ∀ b, StageEntry (j.ctx b) (S b)) :
    ∃ T es, a.model.path S es T ∧ es.length ≤ a.budget + 19 ∧ ∀ b, Result (j.ctx b) (T b) := by
  obtain ⟨U,es,p,le,start,rev⟩ := j.restart a h
  obtain ⟨V,fs,q,bound,endState⟩ := Session.Family.execute_stages (S := U) cs start rev
  obtain ⟨W,gs,r,size,result⟩ := j.close a (S := V) (fun b => j.answer b (endState b).1 (endState b).2)
  exact ⟨W,_,a.model.append (a.model.append p q) r,by rw [List.length_append,List.length_append];omega,result⟩

#print axioms transform
end Joint

end Crypto.Kzg.G1Fft.ARM64
