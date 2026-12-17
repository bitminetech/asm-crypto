import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ScreenStep
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image} {f g : Record}

def ScreenGoal (base : Address) (b : Buffers) (q : Request) (s : Cpu) : Option ReturnSite → Prop
  | some site => Located base (.leave site) s ∧
      reference b.scratch.bytes q = (site.status (statusWord s),none)
  | none => Located base .request s ∧ b.Ready q ∧ LengthInputs s b q

structure Screened (r : Runtime base b q fixed adx auth) (tick : Nat) (x : Point) (f : Record)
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

theorem pair (stack : r.start.regs.get .rsp = d.start.regs.get .rsp) (ta tb : Nat)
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
