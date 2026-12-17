import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Finish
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

structure Completed (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image)
    (tick : Nat) (x : Point) (f : Record) (t : Point) : Prop where
  path : ∃ g z site, Body r image tick x g z site ∧
    Segment r (tick + g.length) z ((Block.leave site).trace z.cpu) t ∧
    f = g ++ record ((Block.leave site).trace z.cpu)
  value : Result image r.start t.cpu b q fixed
  bound : f.length ≤ bodyBudget r image + 32

namespace Completed

theorem safe (done : Completed r image tick x f t) :
    Allowed (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,body,leave,rfl⟩ := done.path
  intro e hit
  exact (List.mem_append.mp hit).elim (body.safe e) (leave.2 e)

theorem end_at (a : Body r image tick x f z site) (first : Entered r x) :
    ∃ t, Completed r image tick x (f ++ record ((Block.leave site).trace z.cpu)) t := by
  obtain ⟨t,seg,value⟩ := a.finish first (tick + f.length)
  refine ⟨t,⟨f,z,site,a,seg,rfl⟩,value,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add a.bound (Block.trace_bound _ _)

theorem pair (level : r.top = d.top) (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62)
    (ta tb : Nat) (a : Entered r x) (c : Entered d y)
    (df : r.start.flags.df = false) (dg : d.start.flags.df = false)
    : ∃ f z t, Completed r image ta x f z ∧ Completed d image tb y f t := by
  have de := a.fixedCPU
  have di := c.fixedCPU
  simp only [platformState,Prod.mk.injEq] at de di
  obtain ⟨f,u,v,site,west,east⟩ := Body.pair level lm rm mapped ta tb a.loop c.loop
    (de.2.2.2.2.2.trans df) (di.2.2.2.2.2.trans dg)
  obtain ⟨z,p⟩ := end_at west a
  obtain ⟨t,w⟩ := end_at east c
  have eq := site.trace_same (west.ready a) (east.ready c) (west.atEnd.trans east.atEnd.symm)
    (west.active.level.trans (level.trans east.active.level.symm))
  rw [← eq] at w
  exact ⟨_,z,t,p,w⟩

#print axioms safe
#print axioms pair
end Completed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
