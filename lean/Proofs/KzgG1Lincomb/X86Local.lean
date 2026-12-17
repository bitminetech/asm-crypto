import Proofs.KzgG1Lincomb.X86Installed

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


open Session

def innerBound (n : Nat) := Loop.budget n * (price + 256) + 1
def instructionBound (n : Nat) := innerBound n + 48

abbrev LocalPath (c : Context) := Walk c.adx c.base c.auth

namespace Joint
variable (j : Joint) {rom : Rom} (i : ∀ b, Installed rom (j.ctx b))

theorem route (b : Bool) {s t : Cpu} {es : Events}
    (p : (network j.session).path b s es t) : LocalPath (j.ctx b) s es t := by
  change Walk j.session.adx j.session.base (j.ctx b).auth s es t at p
  rw [j.base_eq b,j.adx_eq b] at p
  exact p

end Joint

variable {rom : Rom} {a b : Context} {u v w : Cpu} {es fs : Events}

theorem attach (p : LocalPath a u es v) (q : LocalPath a v fs w) :
    LocalPath a u (es ++ fs) w :=
  .append p q

theorem mainPath (p : a.Path u es v) : LocalPath a u es v :=
  .main p

theorem fail (h : Admission rom a) (p : Opening a u) (small : a.req.size < required a.req.n) :
    Answer a u := by
  obtain ⟨path,i,out⟩ := p
  refine ⟨h.ready.next path,i.live,i.stack,?_,?_,?_,fun _ => out,?_⟩
  · rw [i.pc,startOff,if_pos small]
  · intro q _
    exact congrArg (fun m : Arm64.Memory => m.cells q) i.memory
  · rw [i.status];exact Request.short _ _ small
  · rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    apply out
    exact fun hit => h.link.frozen i.val i.isLt (h.ready.write _ (.inr hit)).2

theorem issued (same : Public a b) (ha : Admission rom a) (hb : Admission rom b)
    (p : Opening a u) (q : Opening b v) :
    ∃ x y es, LocalPath a a.entry es x ∧ LocalPath b b.entry es y ∧
      es.length ≤ innerBound a.req.n + 32 ∧ Answer a x ∧ Answer b y := by
  obtain ⟨eq,le⟩ := entry_public same ha.ready hb.ready ha.alive hb.alive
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
    snapshot := fun side => if side then v else u
    opened := by rintro (_|_) <;> [exact p;exact q]
    large := Nat.le_of_not_gt small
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
    (ha : Admission rom a) (hb : Admission rom b) :
    ∃ u v es, LocalPath a a.entry es u ∧ LocalPath b b.entry es v ∧
      es.length ≤ instructionBound a.req.n ∧ Result a u ∧ Result b v := by
  have p : Opening a (captured a) := ha.ready.reserve ha.alive ha.inputs
  have q : Opening b (captured b) := hb.ready.reserve hb.alive hb.inputs
  obtain ⟨u,v,es,left,right,le,x,y⟩ := issued same ha hb p q
  obtain ⟨eq,size⟩ := exit_public same x y
  have f := mainPath (x.exit_path ha.link)
  have g := mainPath (y.exit_path hb.link)
  rw [← eq] at g
  refine ⟨_,_,_,attach left f,attach right g,?_,x.result ha.link,y.result hb.link⟩
  rw [List.length_append]
  rw [instructionBound,show 48 = 32 + 16 by rfl,← Nat.add_assoc]
  exact Nat.add_le_add le size

#print axioms local_pair
end Crypto.Kzg.G1Lincomb.X86_64
