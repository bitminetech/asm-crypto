import Proofs.BlsAggregateKeys.RISCVLoop

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.BlsG1Double (onCurve)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 21000
set_option maxHeartbeats 6200000

def checkBound := BlsKeyValidatePoint.RISCV64.instructionBound + 4
def sumBound := BlsG1AddAffine.RISCV64.traceBound + 100
def roundBound := checkBound + sumBound

variable {s b : Session} {t x : Position} {i : Nat} {k : BLSPubkey} {p q : G1 Fp} {tail : Keys}

theorem checked_pair (same : Public s.cpu b.cpu)
    (l : Ready s i (k::tail) p t) (r : Ready b i (k::tail) p x) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧ e.length ≤ checkBound ∧
      Gated s i k p u ∧ Gated b i k p y := by
  obtain ⟨_,left,h⟩ := l.validate
  obtain ⟨_,right,g⟩ := r.validate
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same h g
  obtain ⟨args,na⟩ := validate_public (localCPU s t) (localCPU b x)
    (by rw [local_pc,local_pc,l.pc,r.pc,same.pc])
  obtain ⟨_,ga,va⟩ := v.gated
  obtain ⟨_,gb,vb⟩ := w.gated
  have gateEq := gate_events (localCPU s u) (localCPU b y) (by rw [local_pc,local_pc,v.pc,w.pc,same.pc])
  rw [← args] at right
  rw [← gateEq] at gb
  refine ⟨_,_,_,(left.append pa).append ga,(right.append pb).append gb,?_,va,vb⟩
  have len : (observations gate (localCPU s u)).length = 1 := by rw [gate_bytes];rfl
  rw [List.length_append,List.length_append,na,len]
  unfold checkBound
  omega

theorem sum_pair (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b)
    (l : Accepted s i p q t) (r : Accepted b i p q x)
    (a : Header.Cursor (header s.cpu) s.cpu.mem i k tail) (d : Header.Cursor (header b.cpu) b.cpu.mem i k tail)
    (curve : onCurve p) (valid : G1.keyValidatePoint k = .ok q) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧
      e.length ≤ sumBound ∧ (model s).atIndex (i+1) tail (G1.add p q) u ∧
      (model b).atIndex (i+1) tail (G1.add p q) y := by
  obtain ⟨_,left,h⟩ := l.add curve valid
  obtain ⟨_,right,g⟩ := r.add curve valid
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := add_pair same h g ls lb
  obtain ⟨args,na⟩ := add_public (localCPU s t) (localCPU b x) (by rw [local_pc,local_pc,l.pc,r.pc,same.pc])
  obtain ⟨_,_,_,runA,runB,m,finalA,finalB⟩ := close_pair same v w a d
  rw [← args] at right
  refine ⟨_,_,_,(left.append pa).append runA,(right.append pb).append runB,?_,finalA,finalB⟩
  rw [List.length_append,List.length_append,na,m]
  unfold sumBound
  omega

theorem iteration (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b) :
    (model s).PairedRound (model b) roundBound := by
  intro i k tail p t x curve left right
  change Ready s i (k::tail) p t at left
  change Ready b i (k::tail) p x at right
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := checked_pair same left right
  cases key : G1.keyValidatePoint k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact v.reject key
    · rw [LoopModel.after,key];exact w.reject key
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same ls lb (v.accept key) (w.accept key)
      (tail := tail) ⟨left.suffix⟩ ⟨right.suffix⟩ curve key
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b)
    (l : Ready s 0 (k::tail) G1.zero t) (r : Ready b 0 (k::tail) G1.zero x) :
    ∃ e u y, Route s t e u ∧ Route b x e y ∧
      e.length ≤ (k::tail).length * roundBound ∧ done s (reference (k::tail)) u ∧
      done b (reference (k::tail)) y :=
  LoopModel.nonempty (model s) (model b) (iteration same ls lb) k tail l r

#print axioms aggregate
end Crypto.BlsAggregateKeys.RISCV64
