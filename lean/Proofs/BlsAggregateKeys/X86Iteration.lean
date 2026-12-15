import Proofs.BlsAggregateKeys.X86Loop

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Double (onCurve)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 21000
set_option maxHeartbeats 5100000

def AdditionImage (adx : Bool) (base : Val) (cpu : Cpu) : Prop :=
  if adx then Fast.AdditionImage base cpu else Base.AdditionImage base cpu

def addBound (adx : Bool) := if adx then BlsG1AddAffine.X86_64.ADX.traceBound
  else BlsG1AddAffine.X86_64.traceBound
def checkBound (adx : Bool) := BlsKeyValidatePoint.X86_64.instructionBound adx + 5
def sumBound (adx : Bool) := addBound adx + 80
def roundBound (adx : Bool) := checkBound adx + sumBound adx

variable {adx : Bool} {base : Val} {s b : Session adx base} {t x : Cpu}
  {i : Nat} {k : BLSPubkey} {p q : G1 Fp} {tail : Keys}

def LoopResources (s : Session adx base) := AdditionImage adx (addBase base) s.cpu

theorem add_pair (same : Public s.cpu b.cpu) (l : Adding s i k p q t) (r : Adding b i k p q x)
    (ls : LoopResources s) (lb : LoopResources b) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧ e.length ≤ addBound adx ∧
      Added s i (G1.add p q) u ∧ Added b i (G1.add p q) y := by
  cases adx
  · exact Base.add_pair same l r ls lb
  · exact Fast.add_pair same l r ls lb

theorem checked_pair (same : Public s.cpu b.cpu)
    (l : Ready s i (k::tail) p t) (r : Ready b i (k::tail) p x) :
    ∃ e u y, s.path t e (execute gate u) ∧
      b.path x e (execute gate y) ∧
      e.length ≤ checkBound adx ∧ Validated s i k p u ∧ Validated b i k p y := by
  obtain ⟨left,h⟩ := l.validate
  obtain ⟨right,g⟩ := r.validate
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := validate_pair same h g
  obtain ⟨args,na⟩ := validate_public t x l.active.live r.active.live (by rw [l.pc,r.pc])
    (by rw [l.active.stack,r.active.stack,same.stack])
  have ga := v.gated.1
  have gb := w.gated.1
  have gateEq := gate_events u y v.active.live w.active.live (by rw [v.pc,w.pc])
  rw [← args] at right
  rw [← gateEq] at gb
  refine ⟨_,u,y,(left.append pa).append ga,(right.append pb).append gb,?_,v,w⟩
  have len : (parentTrace gate u).length = 2 := by rw [gate_bytes];rfl
  rw [List.length_append,List.length_append,na,len]
  unfold checkBound
  omega

theorem sum_pair (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b)
    (l : Accepted s i p q t) (r : Accepted b i p q x)
    (a : Header.Cursor (header s.cpu) (byteView s.cpu.mem) i k tail) (d : Header.Cursor (header b.cpu) (byteView b.cpu.mem) i k tail)
    (curve : onCurve p) (valid : G1.keyValidatePoint k = .ok q) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧
      e.length ≤ sumBound adx ∧ (model s).atIndex (i+1) tail (G1.add p q) u ∧
      (model b).atIndex (i+1) tail (G1.add p q) y := by
  obtain ⟨left,h⟩ := l.add curve valid
  obtain ⟨right,g⟩ := r.add curve valid
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := add_pair same h g ls lb
  obtain ⟨args,na⟩ := add_public t x l.active.live r.active.live (by rw [l.pc,r.pc])
    (by rw [l.active.stack,r.active.stack,same.stack])
  obtain ⟨runA,finalA,midA,copyA⟩ := v.close a
  obtain ⟨runB,finalB,midB,copyB⟩ := w.close d
  obtain ⟨eq,m⟩ := close_public same v w midA midB copyA copyB
  rw [← args] at right
  rw [← eq] at runB
  refine ⟨_,_,_,(left.append pa).append runA,(right.append pb).append runB,?_,finalA,finalB⟩
  rw [List.length_append,List.length_append,na,m]
  unfold sumBound
  omega

theorem iteration (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b) :
    (model s).PairedRound (model b) (roundBound adx) := by
  intro i k tail p t x curve left right
  change Ready s i (k::tail) p t at left
  change Ready b i (k::tail) p x at right
  obtain ⟨e,u,y,pa,pb,n,v,w⟩ := checked_pair same left right
  cases key : G1.keyValidatePoint k with
  | error err =>
    refine ⟨e,_,_,pa,pb,Nat.le_trans n (Nat.le_add_right _ _),?_,?_⟩
    · rw [LoopModel.after,key];exact v.invalid key
    · rw [LoopModel.after,key];exact w.invalid key
  | ok q =>
    obtain ⟨f,z,j,ga,gb,m,fa,fb⟩ := sum_pair same ls lb (v.valid key) (w.valid key)
      (tail := tail) ⟨left.suffix⟩ ⟨right.suffix⟩ curve key
    refine ⟨_,z,j,pa.append ga,pb.append gb,?_,?_,?_⟩
    · rw [List.length_append];exact Nat.add_le_add n m
    · rw [LoopModel.after,key];exact fa
    · rw [LoopModel.after,key];exact fb

theorem aggregate (same : Public s.cpu b.cpu) (ls : LoopResources s) (lb : LoopResources b)
    (l : Ready s 0 (k::tail) G1.zero t) (r : Ready b 0 (k::tail) G1.zero x) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧
      e.length ≤ (k::tail).length * (roundBound adx) ∧ done s (reference (k::tail)) u ∧
      done b (reference (k::tail)) y :=
  LoopModel.nonempty (model s) (model b) (iteration same ls lb) k tail l r

#print axioms aggregate
end Crypto.BlsAggregateKeys.X86_64
