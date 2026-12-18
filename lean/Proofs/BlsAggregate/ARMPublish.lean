import Proofs.BlsAggregate.ARMFinish
import Proofs.BlsAggregate.ARMStart

set_option maxRecDepth 21000
set_option maxHeartbeats 4000000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)

variable {o b s t : State} {p : G2} {k : BLSSignature} {tail : Signatures} {err : BlsError}

def publishBound := 3 + (2179 + BlsG2Affine.ARM64.instructionBound) + 2

theorem compress_pair (same : Public o b) (a : Resources o) (d : Resources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : Compressing o p s) (r : Compressing b p t) :
    ∃ e x y, LinkedExecution (imageAt o.pc) s e x ∧ LinkedExecution (imageAt b.pc) t e y ∧
      e.length ≤ 3 + (2179 + BlsG2Affine.ARM64.instructionBound) ∧ Encoded o p x ∧ Encoded b p y := by
  have pa := compress_path o.pc s l.position.pc (rs.code a.toLoopResources) l.position.live
  have pb := compress_path b.pc t r.position.pc (rt.code d.toLoopResources) r.position.live
  have ha := l.enter
  have hb := r.enter
  obtain ⟨left,ea⟩ := a.compress (rs.more pa) ha
  have other : ∃ c : BlsG2Compress.ARM64.Invocation (compressBase o.pc), c.cpu = compressEntry t := by
    rw [same.pc];exact d.compress (rt.more pb) hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := compress_children a.placed d.placed same.pc same.stack same.layout same.dest ha hb
  have sp : s.sp = t.sp := by rw [l.position.regs.stack,r.position.regs.stack,layoutAt,layoutAt,same.stack]
  obtain ⟨args,len⟩ := compress_public s t (by rw [l.position.pc,r.position.pc,same.pc]) sp
  rw [← args] at pb
  refine ⟨_,x,y,pa.append ax,pb.append bx,?_,hx,hy⟩
  rw [List.length_append,len]
  exact Nat.add_le_add (Nat.le_refl _) n

theorem publish_pair (same : Public o b) (a : Resources o) (d : Resources b)
    (ks : entries o = k::tail) (kt : entries b = k::tail)
    (l : (model o).done (loop G1.zero (k::tail)) s) (r : (model b).done (loop G1.zero (k::tail)) t) :
    ∃ e x y, LinkedExecution (imageAt o.pc) s e x ∧ LinkedExecution (imageAt b.pc) t e y ∧
      e.length ≤ publishBound ∧ Exit o x ∧ Exit b y := by
  have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
  cases val : loop G1.zero (k::tail) with
  | error err =>
    rw [val] at l r
    change Reached o s ∧ Rejected o s at l
    change Reached b t ∧ Rejected b t at r
    have x := invalid_path _ _ l.2.pc (l.1.code a.toLoopResources) l.2.live
    have y := invalid_path _ _ r.2.pc (r.1.code d.toLoopResources) r.2.live
    have obs : decodedEvents invalidSignature s = decodedEvents invalidSignature t := by
      rw [invalid_events,invalid_events,l.2.pc,r.2.pc,same.pc,l.2.stack,r.2.stack,eq]
    rw [← obs] at y
    refine ⟨_,_,_,x,y,?_,invalid_exit a.placed l.2 ks val,invalid_exit d.placed r.2 kt val⟩
    rw [invalid_events]
    unfold publishBound
    change 1 ≤ 3 + (2179 + BlsG2Affine.ARM64.instructionBound) + 2
    omega
  | ok p =>
    rw [val] at l r
    change Reached o s ∧ Compressing o p s at l
    change Reached b t ∧ Compressing b p t at r
    obtain ⟨e,x,y,px,py,n,hx,hy⟩ := compress_pair same a d l.1 r.1 l.2 r.2
    have g := success_path _ _ hx.pc ((l.1.more px).code a.toLoopResources) hx.live
    have h := success_path _ _ hy.pc ((r.1.more py).code d.toLoopResources) hy.live
    have obs : decodedEvents success x = decodedEvents success y := by
      rw [success_events,success_events,hx.pc,hy.pc,same.pc,hx.stack,hy.stack,eq]
    rw [← obs] at h
    refine ⟨_,_,_,px.append g,py.append h,?_,success_exit a.placed hx ks val,success_exit d.placed hy kt val⟩
    rw [List.length_append,success_events]
    exact Nat.add_le_add n (Nat.le_refl 2)

#print axioms compress_pair
#print axioms publish_pair

end Crypto.BlsAggregate.ARM64
