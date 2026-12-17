import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVScreenStep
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

def ScreenGoal (base : Address) (b : Buffers) (q : Request) (s : CPU) : Option ReturnSite → Prop
  | some site => Located base (.leave site) s ∧
      reference b.scratch.bytes q = (site.status (statusWord s),none)
  | none => Located base .request s ∧ b.Ready q ∧ LengthInputs s b q

structure Screened (r : Runtime base b q fixed) (tick : Nat) (x : Point) (f : Record)
    (y : Point) (target : Option ReturnSite) : Prop where
  path : Prefix r tick x f y
  frame : FramedPoint r y
  bound : f.length ≤ 128
  goal : ScreenGoal base b q y.cpu target

namespace Screened
variable {n : Nat} {target : Option ReturnSite}

theorem wrap (a : ScreenStep r tick x f y n) (small : n ≤ 4)
    (goal : ScreenGoal base b q y.cpu target) : Screened r tick x f y target :=
  ⟨a.path,a.frame,a.bound.trans (by omega),goal⟩

theorem bad (a : ScreenStep r tick x f y n) (small : n ≤ 4)
    (space : ¬ b.scratch.bytes < required q) (wrong : ¬Lengths q)
    (loc : Located base (.leave .mismatch) y.cpu) :
    Screened r tick x f y (some .mismatch) := by
  refine wrap a small ⟨loc,?_⟩
  rw [reference,if_neg space,if_pos wrong]
  rfl

theorem pair (stack : r.start.reg 2#5 = d.start.reg 2#5) (ta tb : Nat)
    (a : Beginning r x) (c : Beginning d y) :
    ∃ f z t target, Screened r ta x f z target ∧ Screened d tb y f t target := by
  have level : r.top = d.top := by unfold Runtime.top;rw [stack]
  obtain ⟨u,p,left,inputs,pu⟩ := Counts.opened a ta
  obtain ⟨v,w,right,args,pv⟩ := Counts.opened c tb
  have eq := GuardTrace.trace_same r.entry d.entry (a.pc.trans c.pc.symm) stack
  have l : ScreenStep r ta x (record (Block.entry.trace r.start)) u 1 :=
    ⟨.first p,left,by rw [Iteration.record_length];exact Block.entry.trace_bound _⟩
  have h : ScreenStep d tb y (record (Block.entry.trace d.start)) v 1 :=
    ⟨.first w,right,by rw [Iteration.record_length];exact Block.entry.trace_bound _⟩
  rw [← eq] at h
  by_cases low : b.scratch.bytes < required q
  · rw [if_pos low] at pu pv
    have short : reference b.scratch.bytes q = (1,none) := by rw [reference,if_pos low]
    exact ⟨_,_,_,some .shortSpace,wrap l (by decide) ⟨pu,short⟩,wrap h (by decide) ⟨pv,short⟩⟩
  rw [if_neg low] at pu pv
  obtain ⟨_,_,_,l,h,inputs,args,pu,pv⟩ := Counts.pairA level l h inputs args pu pv
  by_cases goodA : q.cellIndices.size = q.n
  case neg =>
    rw [if_neg goodA] at pu pv
    have wrong : ¬Lengths q := fun h => goodA h.1
    exact ⟨_,_,_,_,bad l (by decide) low wrong pu,bad h (by decide) low wrong pv⟩
  rw [if_pos goodA] at pu pv
  obtain ⟨_,_,_,l,h,inputs,args,pu,pv⟩ := Counts.pairB level l h inputs args pu pv
  by_cases goodB : q.cells.size = q.n
  case neg =>
    rw [if_neg goodB] at pu pv
    have wrong : ¬Lengths q := fun h => goodB h.2.1
    exact ⟨_,_,_,_,bad l (by decide) low wrong pu,bad h (by decide) low wrong pv⟩
  rw [if_pos goodB] at pu pv
  obtain ⟨_,_,_,l,h,inputs,args,pu,pv⟩ := Counts.pairC level l h inputs args pu pv
  by_cases goodC : q.proofs.size = q.n
  case neg =>
    rw [if_neg goodC] at pu pv
    have wrong : ¬Lengths q := fun h => goodC h.2.2
    exact ⟨_,_,_,_,bad l (by decide) low wrong pu,bad h (by decide) low wrong pv⟩
  rw [if_pos goodC] at pu pv
  have ready : b.Ready q := ⟨r.entry.regions.toValid,Nat.le_of_not_lt low,goodA,goodB,goodC⟩
  exact ⟨_,_,_,none,wrap l (by decide) ⟨pu,ready,inputs⟩,wrap h (by decide) ⟨pv,ready,args⟩⟩

#print axioms pair
end Screened
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
