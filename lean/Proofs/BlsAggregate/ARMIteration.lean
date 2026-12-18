import Proofs.BlsAggregate.ARMLoop

set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable {o b s t u : State} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}


theorem Added.progress (v : Placed o) (a : Added o i p s) (rs : Reached o (rotate s))
    (cur : (header o).Cursor o.mem i k tail) :
    (model o).atIndex (i+1) tail p (rotate s) := by
  have next := a.next v cur
  cases tail <;> exact ⟨rs,next⟩

theorem sum_pair (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t) (l : Adding o i p q s) (r : Adding b i p q t)
    (ca : (header o).Cursor o.mem i k tail) (cb : (header b).Cursor b.mem i k tail) :
    ∃ e x y, LinkedExecution (imageAt o.pc) s e x ∧ LinkedExecution (imageAt b.pc) t e y ∧
      e.length ≤ sumBound ∧ (model o).atIndex (i+1) tail (G1.add p q) x ∧
      (model b).atIndex (i+1) tail (G1.add p q) y := by
  have pa := add_path o.pc s l.position.pc (rs.code a) l.position.live
  have pb := add_path b.pc t r.position.pc (rt.code d) r.position.live
  have ha := l.enter
  have hb := r.enter
  obtain ⟨left,ea⟩ := a.add (rs.more pa) ha
  have other : ∃ c : BlsG2Add.ARM64.Invocation (addBase o.pc), c.cpu = addEntry t := by
    rw [same.pc];exact d.add (rt.more pb) hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := add_children a.placed d.placed same.pc same.stack a.aligned ha hb
  have ga := rotation_path o.pc x hx.position.pc ((rs.more (pa.append ax)).code a) hx.position.live
  have gb := rotation_path b.pc y hy.position.pc ((rt.more (pb.append bx)).code d) hy.position.live
  obtain ⟨pc,sp,_⟩ := same.positions l.position r.position
  obtain ⟨args,len⟩ := add_public s t pc sp
  obtain ⟨pc',sp',count⟩ := same.positions hx.position hy.position
  obtain ⟨back,m⟩ := rotation_public x y pc' sp' count
  rw [← args] at pb
  rw [← back] at gb
  have xa := (pa.append ax).append ga
  have xb := (pb.append bx).append gb
  refine ⟨_,_,_,xa,xb,?_,hx.progress a.placed (rs.more xa) ca,hy.progress d.placed (rt.more xb) cb⟩
  rw [List.length_append,List.length_append,len,m,n]
  exact Nat.le_refl _

theorem iteration (same : Public o b) (a : LoopResources o) (d : LoopResources b) :
    (model o).PairedRound (model b) roundBound := by
  intro i k tail p s t left right
  change Reached o s ∧ RoundReady o i (k::tail) p s at left
  change Reached b t ∧ RoundReady b i (k::tail) p t at right
  obtain ⟨e,x,y,pa,pb,n,v,w⟩ := parsed_pair same a d left.1 right.1 left.2 right.2
  have rx := left.1.more pa
  have ry := right.1.more pb
  cases key : G2.uncompress k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact ⟨rx,v.rejected key⟩
    · rw [LoopModel.after,key];exact ⟨ry,w.rejected key⟩
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same a d rx ry (v.adding key) (w.adding key)
      (k := k) (tail := tail) ⟨left.2.suffix⟩ ⟨right.2.suffix⟩
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : RoundReady o 0 (k::tail) G1.zero s) (r : RoundReady b 0 (k::tail) G1.zero t) :
    ∃ e x y, LinkedExecution (imageAt o.pc) s e x ∧ LinkedExecution (imageAt b.pc) t e y ∧
      e.length ≤ (k::tail).length * roundBound ∧
      (model o).done (loop G1.zero (k::tail)) x ∧ (model b).done (loop G1.zero (k::tail)) y :=
  LoopModel.nonempty (model o) (model b) (iteration same a d) k tail ⟨rs,l⟩ ⟨rt,r⟩

#print axioms Added.progress
#print axioms sum_pair
#print axioms iteration
#print axioms aggregate

end Crypto.BlsAggregate.ARM64
