import Proofs.BlsAggregateKeys.ARMLoop

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 21000
set_option maxHeartbeats 5100000

structure LoopResources (s : State) : Prop where
  placed : Placed s
  code : (wrapper s.pc).CodeLoaded s.mem
  validation : ∀ i, i < (header s).count → ValidationImage s.pc (keyView s i)
  addition : AdditionImage (addBase s.pc) s

def checkBound := BlsKeyValidatePoint.ARM64.instructionBound + 4
def sumBound := BlsG1AddAffine.ARM64.stepsBound + 46
def roundBound := checkBound + sumBound

variable {s b t x : State} {i : Nat} {k : BLSPubkey} {p q : G1 Fp} {tail : Keys}

theorem checked_pair (same : Public s b) (ls : LoopResources s) (lb : LoopResources b)
    (l : Ready s i (k::tail) p t) (r : Ready b i (k::tail) p x) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e (runDecoded gate u) ∧
      LinkedExecution (imageAt b.pc) x e (runDecoded gate y) ∧
      e.length ≤ checkBound ∧ Validated s i k p u ∧ Validated b i k p y := by
  have a : Header.Cursor (header s) s.mem i k tail := ⟨l.suffix⟩
  have d : Header.Cursor (header b) b.mem i k tail := ⟨r.suffix⟩
  obtain ⟨left,h⟩ := l.validate ls.placed ls.code
  obtain ⟨right,g⟩ := r.validate lb.placed lb.code
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same h g ls.placed lb.placed
    (ls.validation _ a.inside) (lb.validation _ d.inside)
  obtain ⟨args,na⟩ := validate_public t x (by rw [l.pc,r.pc,same.pc])
    (by rw [l.active.stack,r.active.stack,same.stack])
  have ga := (v.gate_path ls.code).1
  have gb := (w.gate_path lb.code).1
  have gateEq : decodedEvents gate u = decodedEvents gate y := by
    rw [gate_events,gate_events,v.pc,w.pc,v.active.stack,w.active.stack,v.status,w.status,same.pc,same.stack]
  rw [← args] at right
  rw [← gateEq] at gb
  refine ⟨_,u,y,(left.append pa).append ga,(right.append pb).append gb,?_,v,w⟩
  rw [List.length_append,List.length_append,na,gate_events,List.length_singleton]
  unfold checkBound
  omega

theorem sum_pair (same : Public s b) (ls : LoopResources s) (lb : LoopResources b)
    (l : Accepted s i p q t) (r : Accepted b i p q x)
    (a : Header.Cursor (header s) s.mem i k tail) (d : Header.Cursor (header b) b.mem i k tail)
    (curve : onCurve p) (valid : G1.keyValidatePoint k = .ok q) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ sumBound ∧ (model s).atIndex (i+1) tail (G1.add p q) u ∧
      (model b).atIndex (i+1) tail (G1.add p q) y := by
  obtain ⟨left,h⟩ := l.add ls.placed curve valid ls.code
  obtain ⟨right,g⟩ := r.add lb.placed curve valid lb.code
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := add_pair same h g ls.addition lb.addition
  obtain ⟨args,na⟩ := add_public t x (by rw [l.pc,r.pc,same.pc])
    (by rw [l.active.stack,r.active.stack,same.stack])
  obtain ⟨runA,finalA,midA,copyA⟩ := v.close ls.placed ls.addition a ls.code
  obtain ⟨runB,finalB,midB,copyB⟩ := w.close lb.placed lb.addition d lb.code
  obtain ⟨eq,m⟩ := close_public same v w midA midB copyA copyB
  rw [← args] at right
  rw [← eq] at runB
  refine ⟨_,_,_,(left.append pa).append runA,(right.append pb).append runB,?_,finalA,finalB⟩
  rw [List.length_append,List.length_append,na,m]
  unfold sumBound
  omega

theorem iteration (same : Public s b) (ls : LoopResources s) (lb : LoopResources b) :
    (model s).PairedRound (model b) roundBound := by
  intro i k tail p t x curve left right
  change Ready s i (k::tail) p t at left
  change Ready b i (k::tail) p x at right
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := checked_pair same ls lb left right
  cases key : G1.keyValidatePoint k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact v.invalid key ls.code
    · rw [LoopModel.after,key];exact w.invalid key lb.code
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same ls lb (v.valid key ls.code) (w.valid key lb.code)
      (tail := tail) ⟨left.suffix⟩ ⟨right.suffix⟩ curve key
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public s b) (ls : LoopResources s) (lb : LoopResources b)
    (l : Ready s 0 (k::tail) G1.zero t) (r : Ready b 0 (k::tail) G1.zero x) :
    ∃ e u y, LinkedExecution (imageAt s.pc) t e u ∧ LinkedExecution (imageAt b.pc) x e y ∧
      e.length ≤ (k::tail).length * roundBound ∧ done s (reference (k::tail)) u ∧
      done b (reference (k::tail)) y :=
  LoopModel.nonempty (model s) (model b) (iteration same ls lb) k tail l r

end Crypto.BlsAggregateKeys.ARM64
