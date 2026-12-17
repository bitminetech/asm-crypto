import Proofs.KzgG1Lincomb.ARMInstalled

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Session

def innerBound (n : Nat) := Loop.budget n * (price + 256) + 1
def instructionBound (n : Nat) := innerBound n + 48

abbrev LocalPath (c : Context) := Walk c.base

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

theorem route (b : Bool) {s t : State} {es : Events}
    (p : (network j.session).path b s es t) : LocalPath (j.ctx b) s es t := by
  change Walk j.session.base s es t at p
  rw [j.base_eq b] at p
  exact p

end Joint

variable {rom : Rom} {a b : Context} {u v w : State} {es fs : Events}

theorem attach (p : LocalPath a u es v) (q : LocalPath a v fs w) :
    LocalPath a u (es ++ fs) w :=
  ⟨p.1.append q.1,Crypto.AES128CTR.ARM64.RegisterFrame.trans p.2 q.2⟩

theorem mainPath (p : a.Path u es v) : LocalPath a u es v :=
  main_walk p

theorem fail (h : Admission rom a) (p : Opening a u) (small : a.req.size < required a.req.n) :
    Answer a u := by
  obtain ⟨path,i,out⟩ := p
  refine ⟨h.ready.next path,i.live,i.stack,?_,?_,?_,fun _ => out⟩
  · rw [i.pc,startOff,if_pos small]
  · intro q _
    exact congrArg (fun m : Arm64.Memory => m.cells q) i.memory
  · rw [i.status];exact Request.short _ _ small

theorem issued (same : Public a b) (ha : Admission rom a) (hb : Admission rom b)
    (p : Opening a u) (q : Opening b v) (ret : a.entry.readReg64 .lr = b.entry.readReg64 .lr) :
    ∃ x y es, LocalPath a a.entry es x ∧ LocalPath b b.entry es y ∧
      es.length ≤ innerBound a.req.n + 32 ∧ Answer a x ∧ Answer b y := by
  obtain ⟨eq,le⟩ := entry_public same ha.ready hb.ready ha.alive hb.alive ha.inputs hb.inputs
  have left := mainPath p.1
  have right := mainPath q.1
  rw [← eq] at right
  by_cases small : a.req.size < required a.req.n
  · have short : b.req.size < required b.req.n := by rw [← same.req];exact small
    exact ⟨u,v,_,left,right,le.trans (Nat.le_add_left _ _),fail ha p small,fail hb q short⟩
  let j : Joint := {
    ctx := fun side => if side then b else a
    same := same
    ready := by rintro (_|_) <;> [exact ha.ready; exact hb.ready]
    inputs := by rintro (_|_) <;> [exact ha.inputs; exact hb.inputs]
    alive := by rintro (_|_) <;> [exact ha.alive; exact hb.alive]
    link := by rintro (_|_) <;> [exact ha.link; exact hb.link]
    ret := ret
    snapshot := fun side => if side then v else u
    opened := by rintro (_|_) <;> [exact p;exact q]
    large := Nat.le_of_not_gt small
    access := by rintro (_|_) <;> [exact ha.images.access;exact hb.images.access]
  }
  have placed (side : Bool) : Installed rom (j.ctx side) := by
    cases side
    · exact ha.images
    · exact hb.images
  obtain ⟨T,⟨fs,r,k⟩,answer⟩ := j.execute placed
  refine ⟨T false,T true,_,attach left (j.route false (r false)),attach right (j.route true (r true)),
    ?_,answer false,answer true⟩
  change fs.length ≤ innerBound a.req.n at k
  rw [List.length_append,Nat.add_comm]
  exact Nat.add_le_add k le

theorem local_pair {rom : Rom} {a b : Context} (same : Public a b)
    (ha : Admission rom a) (hb : Admission rom b) (ret : a.entry.readReg64 .lr = b.entry.readReg64 .lr) :
    ∃ u v es, LocalPath a a.entry es u ∧ LocalPath b b.entry es v ∧
      es.length ≤ instructionBound a.req.n ∧ Result a u ∧ Result b v := by
  have p : Opening a (captured a) := ha.ready.reserve ha.alive ha.inputs
  have q : Opening b (captured b) := hb.ready.reserve hb.alive hb.inputs
  obtain ⟨u,v,es,left,right,le,x,y⟩ := issued same ha hb p q ret
  obtain ⟨eq,size⟩ := exit_public same x y ha.link hb.link ret
  have f := mainPath (x.exit_path ha.link)
  have g := mainPath (y.exit_path hb.link)
  rw [← eq] at g
  refine ⟨_,_,_,attach left f,attach right g,?_,x.result ha.link,y.result hb.link⟩
  rw [List.length_append]
  rw [instructionBound,show 48 = 32 + 16 by rfl,← Nat.add_assoc]
  exact Nat.add_le_add le size

#print axioms local_pair
end Crypto.Kzg.G1Lincomb.ARM64
