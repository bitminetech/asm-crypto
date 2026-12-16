import Proofs.KzgFft.Engine

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.Fft.Engine
open Crypto.Kzg.BatchInverse (Stack Outside FieldCall residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
variable {r : Request} {f : Stack} {S E : Type} {A : Engine r f S E}

theorem pair_step (control : A.Ordinary) (ops : A.Operations)
    {s : S} {d m j : Nat} {x : Samples r.k} (size : 2^r.k = m*(2*2^d))
    (hj : j < m*2^d) (start : A.asLoop.atPhase s (.butterfly d m j))
    (stage : A.asLoop.Stage s x size j) :
    ∃ t, A.asLoop.Run s t 1 ∧ A.asLoop.atPhase t (nextPair r.k d m j) ∧
      A.asLoop.Stage t x size (j+1) := by
  let c : Cursor := ⟨d,m,j⟩
  let lowVal := fun b => (x b)[low (2^d) j]'(low_lt size hj)
  let hiVal := fun b => (x b)[high (2^d) j]'(high_lt size hj)
  let root := fun b => (table (A.roots b) r.inverse)[twiddle m (2^d) j]'(root_lt size hj)
  let prod := fun b => product (table (A.roots b) r.inverse) (x b) size hj
  have valid := pair_valid size hj r.inverse
  obtain ⟨a,pa,ready,localA,roots⟩ := ops.locate size hj start
  have current (b : Bool) : Current r (x b) (A.roots b) size j (A.memory a b) :=
    ⟨PartialStage.move (stage b) A.layout (localA b),roots b⟩
  obtain ⟨b,pb,mulDone,mul⟩ := ops.call (c := c) (op := .mul) (x := hiVal) (y := root)
    ready valid (fun b => (current b).mul hj f)
  have subIn (z : Bool) := (current z).sub A.layout hj (mul z)
  obtain ⟨u,pu,subDone,sub⟩ := ops.call (c := c) (op := .sub) (x := lowVal) (y := prod)
    mulDone valid subIn
  obtain ⟨v,pv,addDone,add⟩ := ops.call (c := c) (op := .add) (x := lowVal) (y := prod)
    subDone valid (fun z => add_inputs A.layout valid (subIn z) (sub z))
  obtain ⟨w,pw,copied,copy⟩ := ops.copy (c := c) addDone valid.lo
  have bound : j < r.n / 2 := by
    unfold Request.n
    rw [size,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    exact hj
  obtain ⟨t,pt,done,localT⟩ := control.next copied bound
  refine ⟨t,((((((pa.route.more pb).more pu).more pv).more pw).more pt).run (by decide)),done,?_⟩
  intro z
  exact PartialStage.move ((current z).advance hj
    (butterfly A.layout valid (mul z) (sub z) (add z) (copy z))) A.layout (localT z)

theorem backward_step (control : A.Ordinary) (ops : A.Operations) {s : S}
    (entry : A.holds s (.phase .mode)) (inv : r.inverse = true) :
    ∃ t, A.asLoop.Run s t 1 ∧ A.asLoop.atPhase t (.normalize 0) ∧ A.asLoop.EqData s t := by
  obtain ⟨a,pa,ready,keep,h⟩ := ops.write entry inv
  obtain ⟨b,pb,doubled,add⟩ := ops.call (c := ⟨0,0,0⟩) (op := .double)
    (x := fun _ => half r.k) (y := fun _ => half r.k) ready trivial (fun z => ⟨h z,h z⟩)
  have factor : A.Factor b := by
    intro z
    rw [← scale_eq A.layout.valid.bound]
    exact (add z).result
  obtain ⟨t,pt,done,stable⟩ := control.init doubled factor
  have fixed : A.Local s t :=
    fun z => ((keep z).trans (accumulator_effect A.layout (add z))).trans (stable z)
  exact ⟨t,((pa.route.more pb).more pt).run (by decide),done,fixed.eqData⟩

theorem scale_step (control : A.Ordinary) (ops : A.Operations)
    {s : S} {j : Nat} {x : Samples r.k} (hj : j < 2^r.k)
    (entry : A.asLoop.atPhase s (.normalize j)) (p : A.asLoop.Scaling s x j) :
    ∃ t, A.asLoop.Run s t 1 ∧ A.asLoop.atPhase t (nextScale r.k j) ∧ A.asLoop.Scaling t x (j+1) := by
  have current (z : Bool) : Scaled r f (x z) j (A.memory s z) := ⟨p z,ops.factor entry z⟩
  obtain ⟨a,pa,ready,mul⟩ := ops.call (c := ⟨0,0,j⟩) (op := .scale)
    (x := fun z => (x z)[j]'hj) (y := fun _ => scale r.k)
    entry hj (fun z => (current z).input hj)
  obtain ⟨b,pb,copied,copy⟩ := ops.scaleCopy (j := j) ready hj
  have next (z : Bool) := (current z).advance A.layout hj (mul z) (copy z)
  obtain ⟨t,pt,done,keep⟩ := control.scaleNext copied hj (fun z => (next z).2)
  refine ⟨t,((pa.route.more pb).more pt).run (by decide),done,?_⟩
  intro z
  change PartialNormalize (x z) (j+1) (cells r.state (A.memory t z))
  rw [← keep z]
  exact (next z).1

theorem steps (control : A.Ordinary) (ops : A.Operations) : A.asLoop.Steps where
  openStage entry positive := by
    obtain ⟨t,path,ready,keep⟩ := control.start entry positive
    exact ⟨t,path.route.run (by decide),ready,keep.eqData⟩
  pair := pair_step control ops
  advance entry := by
    obtain ⟨t,path,ready,keep⟩ := control.advance entry
    exact ⟨t,path.route.run (by decide),ready,keep.eqData⟩
  finish entry := by
    obtain ⟨t,path,ready,keep⟩ := control.finish entry
    exact ⟨t,path.route.run (by decide),ready,keep.eqData⟩
  forward entry forward := by
    obtain ⟨t,path,ready,keep⟩ := control.forward entry forward
    exact ⟨t,path.route.run (by decide),ready,keep.eqData⟩
  backward := backward_step control ops
  scale := scale_step control ops

#print axioms steps
end Crypto.Kzg.Fft.Engine
