import Proofs.BlsAggregate.ARMPublish

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (G1)

structure SamePublic (s t : State) : Prop extends Public s t where
  input : listBase s = listBase t
  link : s.readReg64 .lr = t.readReg64 .lr
  signatures : entries s = entries t

def instructionBound (s : State) := (entries s).length * roundBound + publishBound + 55

variable {s t : State}

theorem to_exit (a : Resources s) (b : Resources t) (same : SamePublic s t) :
    ∃ e x y, LinkedExecution (imageAt s.pc) s e x ∧ LinkedExecution (imageAt t.pc) t e y ∧
      e.length ≤ (entries s).length * roundBound + publishBound + 47 ∧ Exit s x ∧ Exit t y := by
  obtain ⟨l,pa⟩ := a.capture
  obtain ⟨r,pb⟩ := b.capture
  have common : captureEvents s.pc s.sp (listBase s) (decide ((header s).count = 0)) =
      captureEvents t.pc t.sp (listBase t) (decide ((header t).count = 0)) := by
    rw [same.pc,same.stack,same.input,same.layout]
  rw [← common] at pb
  have count : (entries s).length = (header s).count := Header.count_eq _ _
  have size : (captureEvents s.pc s.sp (listBase s) (decide ((header s).count = 0))).length = 12 := rfl
  cases ks : entries s with
  | nil =>
    have kt := same.signatures.symm.trans ks
    have x := empty_path s.pc _ (l.empty_pc ks) (pa.keeps_code a.code) (l.live.trans a.live)
    have y := empty_path t.pc _ (r.empty_pc kt) (pb.keeps_code b.code) (r.live.trans b.live)
    have obs : decodedEvents emptyList (afterCapture s) = decodedEvents emptyList (afterCapture t) := by
      rw [empty_events,empty_events,l.empty_pc ks,r.empty_pc kt,l.stack,r.stack,same.pc,same.stack]
    rw [← obs] at y
    refine ⟨_,_,_,pa.append x,pb.append y,?_,empty_exit a.placed l ks a.live,empty_exit b.placed r kt b.live⟩
    rw [List.length_append,size,empty_events]
    have two : (emptyTrace (afterCapture s).pc (afterCapture s).sp).length = 2 := rfl
    rw [two]
    omega
  | cons k tail =>
    have kt := same.signatures.symm.trans ks
    have nz : (header s).count ≠ 0 := by rw [← count,ks,List.length_cons];omega
    have nonzero : (header t).count ≠ 0 := by rw [← same.layout];exact nz
    obtain ⟨ax,px,hx⟩ := a.start ⟨_,pa⟩ l nz
    obtain ⟨ay,py,hy⟩ := b.start ⟨_,pb⟩ r nonzero
    have cx := l.pc
    have cy := r.pc
    rw [if_neg nz] at cx
    rw [if_neg nonzero,← same.pc] at cy
    rw [← same.pc] at ay
    obtain ⟨obs,m⟩ := setup_observations _ _ _ cx cy (by rw [l.stack,r.stack,same.stack]) ax ay
    rw [← obs] at py
    rw [ks] at hx
    rw [kt] at hy
    have startA := pa.append px
    have startB := pb.append py
    obtain ⟨e,u,v,lu,rv,n,hu,hv⟩ := aggregate same.toPublic a.toLoopResources b.toLoopResources
      ⟨_,startA⟩ ⟨_,startB⟩ hx hy
    obtain ⟨f,x,y,ex,ey,g,fx,fy⟩ := publish_pair same.toPublic a b ks kt hu hv
    refine ⟨_,_,_,(startA.append lu).append ex,(startB.append rv).append ey,?_,fx,fy⟩
    rw [List.length_append,List.length_append,List.length_append,size,m]
    omega

theorem paired_serial (a : Resources s) (b : Resources t) (same : SamePublic s t) :
    ∃ u v e, LinkedExecution (imageAt s.pc) s e u ∧ LinkedExecution (imageAt t.pc) t e v ∧
      e.length ≤ instructionBound s ∧ SerialResult s u ∧ SerialResult t v := by
  obtain ⟨e,x,y,l,r,n,f,g⟩ := to_exit a b same
  obtain ⟨sa,ra⟩ := finish a l f
  obtain ⟨sb,rb⟩ := finish b r g
  have ret : exitTrace s = exitTrace t := by
    unfold exitTrace;rw [same.pc,same.stack,same.link]
  rw [← ret] at sb
  refine ⟨_,_,_,sa,sb,?_,ra,rb⟩
  have last : (exitTrace s).length = 8 := rfl
  rw [List.length_append,last,instructionBound]
  omega

#print axioms to_exit
#print axioms paired_serial

end Crypto.BlsAggregate.ARM64
