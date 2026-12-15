import Proofs.BlsAggregateKeys.X86Begin

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 21000
set_option maxHeartbeats 5700000

def instructionBound (adx : Bool) (s : Cpu) := (list s).length * roundBound adx + 139

variable {adx : Bool} {base : Val} {s t : Session adx base}

theorem fragment_lengths :
    capture.length = 13 ∧ setup.length = 43 ∧ restore.length = 8 ∧ emptyList.length = 2 := by
  decide +kernel

theorem reached (a : LoopResources s) (b : LoopResources t) (same : Public s.cpu t.cpu) :
    ∃ e u v, s.path s.cpu e u ∧ t.path t.cpu e v ∧
      e.length ≤ (list s.cpu).length * roundBound adx + 56 ∧ done s (reference (list s.cpu)) u ∧
        done t (reference (list t.cpu)) v := by
  have count : (list s.cpu).length = (header s.cpu).count := Header.count_eq _ _
  have eq := same.keys
  have cs := s.enter.2.1
  have ct := t.enter.2.1
  have cap := capture_public _ _ s.res.live t.res.live (s.res.pc.trans t.res.pc.symm) same.stack same.input
  cases keys : list s.cpu with
  | nil =>
    have nil : (header s.cpu).count = 0 := count.symm.trans (by rw [keys];rfl)
    obtain ⟨l,r,pc⟩ := s.empty nil
    obtain ⟨g,h,pc'⟩ := t.empty (same.layout ▸ nil)
    have common : parentTrace emptyList (afterCapture s.cpu) = parentTrace emptyList (afterCapture t.cpu) := by
      rw [empty_events _ cs.live,empty_events _ ct.live,pc,pc']
    rw [← cap,← common] at g
    rw [← eq,keys]
    refine ⟨_,_,_,l,g,?_,r,h⟩
    rw [List.length_append,parent_trace_length,parent_trace_length,fragment_lengths.1,
      fragment_lengths.2.2.2,List.length_nil,Nat.zero_mul];decide
  | cons k tail =>
    have nz : (header s.cpu).count ≠ 0 := by rw [← count,keys,List.length_cons];omega
    obtain ⟨l,x,g,space,w⟩ := s.start nz
    obtain ⟨r,y,h,_,v⟩ := t.start (same.layout ▸ nz)
    have sp : (afterCapture s.cpu).regs.get .rsp = (afterCapture t.cpu).regs.get .rsp := by
      rw [cs.stack,ct.stack,same.stack]
    have common := setup_public _ _ base g h cs.live ct.live sp space s.rights t.rights w v
    rw [← cap,← common] at r
    rw [keys] at x
    rw [← eq,keys] at y
    obtain ⟨e,u,v,pa,pb,n,fa,fb⟩ := aggregate same a b x y
    rw [← eq,keys]
    refine ⟨_,u,v,l.append pa,r.append pb,?_,fa,fb⟩
    rw [List.length_append,List.length_append,parent_trace_length,parent_trace_length,
      fragment_lengths.1,fragment_lengths.2.1]
    omega

private theorem publish_bound (base : Val) (s : Cpu) (answer : Sum) :
    (publishTrace base s answer).length ≤ 75 := by
  cases answer
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem paired_serial (a : LoopResources s) (b : LoopResources t) (same : Public s.cpu t.cpu) :
    ∃ e u v, s.path s.cpu e u ∧ t.path t.cpu e v ∧
      e.length ≤ instructionBound adx s.cpu ∧ Result s.cpu u ∧ Result t.cpu v := by
  obtain ⟨e,x,y,l,r,n,fa,fb⟩ := reached a b same
  obtain ⟨u,xa,h⟩ := publish_result fa
  obtain ⟨v,yb,g⟩ := publish_result fb
  obtain ⟨sa,ra⟩ := finish (s := s) (l.append xa) h
  obtain ⟨sb,rb⟩ := finish (s := t) (r.append yb) g
  have out : publishTrace base s.cpu (reference (list s.cpu)) =
      publishTrace base t.cpu (reference (list t.cpu)) := by
    rw [same.keys]
    cases reference (list t.cpu) <;> simp only [publishTrace,same.stack,same.output]
  have ret := restore_public u v h.live g.live (h.pc.trans g.pc.symm)
    (by rw [h.stack,g.stack,same.stack])
  rw [← out,← ret] at sb
  refine ⟨_,_,_,sa,sb,?_,ra,rb⟩
  have copy := publish_bound base s.cpu (reference (list s.cpu))
  rw [List.length_append,List.length_append,parent_trace_length,fragment_lengths.2.2.1,instructionBound]
  omega

#print axioms paired_serial
end Crypto.BlsAggregateKeys.X86_64
