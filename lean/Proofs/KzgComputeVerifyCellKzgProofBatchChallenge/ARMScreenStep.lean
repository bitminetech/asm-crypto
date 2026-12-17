import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengthRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image} {f g : Record} {fp : BitVec 32}

/-- Every step starts at the clock immediately after the preceding trace. -/
inductive Prefix (r : Runtime base b q fixed) (tick : Nat) (x : Point) :
    Record → Point → Prop
  | first {es : Trace} {y : Point} (path : Segment r tick x es y) :
      Prefix r tick x (record es) y
  | next {f : Record} {y z : Point} {es : Trace} (path : Prefix r tick x f y)
      (step : Segment r (tick + f.length) y es z) : Prefix r tick x (f ++ record es) z

theorem Prefix.safe (path : Prefix r tick x f y) :
    Allowed (ownership b (stack r.start) fixed) f := by
  induction path with
  | first step => exact step.2
  | next path step ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (ih e) (step.2 e)

structure ScreenStep (r : Runtime base b q fixed) (tick : Nat) (x : Point)
    (f : Record) (y : Point) (n : Nat) : Prop where
  path : Prefix r tick x f y
  frame : FramedPoint r y
  bound : f.length ≤ n * 32

theorem ScreenStep.extend {n : Nat} {block : Block} (a : ScreenStep r tick x f y n)
    (step : Segment r (tick + f.length) y (block.trace y.cpu) z) (ready : FramedPoint r z) :
    ScreenStep r tick x (f ++ record (block.trace y.cpu)) z (n+1) := by
  refine ⟨a.path.next step,ready,?_⟩
  rw [List.length_append,Iteration.record_length,Nat.add_mul,one_mul]
  exact Nat.add_le_add a.bound (block.trace_bound _)

namespace Counts
variable {ta tb n : Nat} {left right : Point}

theorem pairA (level : r.top = d.top)
    (p : ScreenStep r ta left f x n) (w : ScreenStep d tb right f y n)
    (a : BlockInputs x.cpu b q) (c : BlockInputs y.cpu b q)
    (px : Located base .lengthA x.cpu) (py : Located base .lengthA y.cpu) :
    ∃ g z t, ScreenStep r ta left g z (n+1) ∧ ScreenStep d tb right g t (n+1) ∧
      LengthInputs z.cpu b q ∧ LengthInputs t.cpu b q ∧
      z.cpu.pc = base + (if q.cellIndices.size = q.n then 104#64 else 496#64) ∧
      t.cpu.pc = base + (if q.cellIndices.size = q.n then 104#64 else 496#64) := by
  obtain ⟨z,path,ok,data,loc⟩ := runA p.frame a px (ta + f.length)
  obtain ⟨t,step,live,inputs,dst⟩ := runA w.frame c py (tb + f.length)
  have lt := p.frame.active.context.rights
  have rt := w.frame.active.context.rights
  have v := r.entry.regions.toValid
  obtain ⟨_,prior,dl⟩ := effectA a v px lt
  obtain ⟨_,post,dr⟩ := effectA c v py rt
  have eq := sameA a c (px.trans py.symm)
    (p.frame.active.level.trans (level.trans w.frame.active.level.symm))
    (lt.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide))
    (rt.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide))
    (dl.trans dr.symm) prior.stack post.stack
  have second := w.extend (block := .lengthA) step live
  rw [← eq] at second
  exact ⟨_,z,t,p.extend (block := .lengthA) path ok,second,data,inputs,loc,dst⟩

#print axioms pairA

theorem pairB (level : r.top = d.top)
    (p : ScreenStep r ta left f x n) (w : ScreenStep d tb right f y n)
    (a : LengthInputs x.cpu b q) (c : LengthInputs y.cpu b q)
    (px : Located base .lengthB x.cpu) (py : Located base .lengthB y.cpu) :
    ∃ g z t, ScreenStep r ta left g z (n+1) ∧ ScreenStep d tb right g t (n+1) ∧
      LengthInputs z.cpu b q ∧ LengthInputs t.cpu b q ∧
      z.cpu.pc = base + (if q.cells.size = q.n then 116#64 else 496#64) ∧
      t.cpu.pc = base + (if q.cells.size = q.n then 116#64 else 496#64) := by
  obtain ⟨z,path,ok,data,loc⟩ := runB p.frame a px (ta + f.length)
  obtain ⟨t,step,live,inputs,dst⟩ := runB w.frame c py (tb + f.length)
  have lt := p.frame.active.context.rights
  have rt := w.frame.active.context.rights
  have v := r.entry.regions.toValid
  obtain ⟨_,prior,dl⟩ := effectB a v px lt
  obtain ⟨_,post,dr⟩ := effectB c v py rt
  have eq := sameB a c (px.trans py.symm)
    (p.frame.active.level.trans (level.trans w.frame.active.level.symm))
    (lt.header v.cells (by simp [Buffers.shared]) 16 (by decide))
    (rt.header v.cells (by simp [Buffers.shared]) 16 (by decide))
    (dl.trans dr.symm) prior.stack post.stack
  have second := w.extend (block := .lengthB) step live
  rw [← eq] at second
  exact ⟨_,z,t,p.extend (block := .lengthB) path ok,second,data,inputs,loc,dst⟩

#print axioms pairB

theorem pairC (level : r.top = d.top)
    (p : ScreenStep r ta left f x n) (w : ScreenStep d tb right f y n)
    (a : LengthInputs x.cpu b q) (c : LengthInputs y.cpu b q)
    (px : Located base .lengthC x.cpu) (py : Located base .lengthC y.cpu) :
    ∃ g z t, ScreenStep r ta left g z (n+1) ∧ ScreenStep d tb right g t (n+1) ∧
      LengthInputs z.cpu b q ∧ LengthInputs t.cpu b q ∧
      z.cpu.pc = base + (if q.proofs.size = q.n then 128#64 else 496#64) ∧
      t.cpu.pc = base + (if q.proofs.size = q.n then 128#64 else 496#64) := by
  obtain ⟨z,path,ok,data,loc⟩ := runC p.frame a px (ta + f.length)
  obtain ⟨t,step,live,inputs,dst⟩ := runC w.frame c py (tb + f.length)
  have lt := p.frame.active.context.rights
  have rt := w.frame.active.context.rights
  have v := r.entry.regions.toValid
  obtain ⟨_,prior,dl⟩ := effectC a v px lt
  obtain ⟨_,post,dr⟩ := effectC c v py rt
  have eq := sameC a c (px.trans py.symm)
    (p.frame.active.level.trans (level.trans w.frame.active.level.symm))
    (lt.header v.proofs (by simp [Buffers.shared]) 16 (by decide))
    (rt.header v.proofs (by simp [Buffers.shared]) 16 (by decide))
    (dl.trans dr.symm) prior.stack post.stack
  have second := w.extend (block := .lengthC) step live
  rw [← eq] at second
  exact ⟨_,z,t,p.extend (block := .lengthC) path ok,second,data,inputs,loc,dst⟩

#print axioms pairC
end Counts
#print axioms Prefix.safe
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
