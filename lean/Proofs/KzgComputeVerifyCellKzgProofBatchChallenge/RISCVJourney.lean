import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPlacementRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image} {f g : Record}

/-- Machine schedules from the external entry point to the caller. -/
inductive Execution (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | early {f z t site} (opening : Prefix r tick x f z)
      (pc : Located base (.leave site) z.cpu)
      (closing : Segment r (tick + f.length) z ((Block.leave site).trace z.cpu) t) :
      Execution r image tick x (f ++ record ((Block.leave site).trace z.cpu)) t
  | full {f g y z t site} (opening : Prefix r tick x f y)
      (body : BodyPath r image (tick + f.length) y g z)
      (pc : Located base (.leave site) z.cpu)
      (closing : Segment r (tick + f.length + g.length) z ((Block.leave site).trace z.cpu) t) :
      Execution r image tick x (f ++ (g ++ record ((Block.leave site).trace z.cpu))) t

structure Outcome (s u : CPU) (b : Buffers) (q : Request) (fixed : Region → Prop) : Prop where
  result : Result s u b q fixed
  scratch : (b.scratch.bytes < required q ∨ ¬ Lengths q) →
    Same s.mem u.mem b.scratch

structure Done (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) (f : Record) (z : Point) : Prop where
  path : Execution r image tick x f z
  bound : f.length ≤ 192 + bodyBudget r image
  result : Outcome r.start z.cpu b q fixed
  safe : Iteration.Safe (ownership b (stack r.start) fixed) f

namespace Done

theorem early (p : ReturnedEarly r tick x f z) :
    Done r image tick x f z :=
  by
    obtain ⟨g,y,site,path,pc,leave,rfl⟩ := p.closing
    exact ⟨.early path pc leave,p.bound.trans (by omega),⟨p.value,fun _ => p.scratch⟩,p.path.safe⟩

theorem finish (p : ToLoop r tick x f y)
    (h : Completed r image (tick + f.length) y g z) :
    Done r image tick x (f ++ g) z := by
  refine ⟨?_,?_,⟨h.value,?_⟩,?_⟩
  · obtain ⟨body,last,site,ran,step,rfl⟩ := h.path
    exact .full p.path ran.path ran.atEnd step
  · rw [List.length_append]
    have := p.bound
    have := h.bound
    omega
  · intro reject
    exact False.elim (reject.elim (Nat.not_lt.mpr p.ready.capacity) (fun bad => bad p.ready.lengths))
  · intro e hit
    exact (List.mem_append.mp hit).elim (p.path.safe e) (h.safe e)

theorem pair (stack : r.start.reg 2#5 = d.start.reg 2#5)
    (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62)
    (ta tb : Nat) (a : Beginning r x) (c : Beginning d y)

    : ∃ f z t, Done r image ta x f z ∧ Done d image tb y f t := by
  have level : r.top = d.top := by unfold Runtime.top;rw [stack]
  obtain ⟨f,u,v,target,p,w⟩ := Screened.pair stack ta tb a c
  cases target with
  | some site =>
    obtain ⟨g,z,t,west,east⟩ := ReturnedEarly.pair level p w
    exact ⟨g,z,t,early west,early east⟩
  | none =>
    obtain ⟨g,m,n,l,h⟩ := ToLoop.pair level p w
    obtain ⟨es,z,t,west,east⟩ := Completed.pair level lm rm mapped
      (ta + g.length) (tb + g.length) l.entered h.entered
    exact ⟨_,z,t,finish l west,finish h east⟩

#print axioms finish
#print axioms pair
end Done
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
