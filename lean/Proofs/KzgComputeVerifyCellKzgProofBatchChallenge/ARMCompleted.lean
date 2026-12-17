import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFinish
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

structure Completed (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.ARM64.Image) (fp : BitVec 32)
    (tick : Nat) (x : Point) (f : Record) (t : Point) : Prop where
  path : ∃ g z site, Body r image fp tick x g z site ∧
    Segment r (tick + g.length) z ((Block.leave site).trace z.cpu) t ∧
    f = g ++ record ((Block.leave site).trace z.cpu)
  value : Result image r.start t.cpu b q fixed
  bound : f.length ≤ bodyBudget r image + 32

namespace Completed

theorem safe (done : Completed r image fp tick x f t) :
    Allowed (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,body,leave,rfl⟩ := done.path
  intro e hit
  exact (List.mem_append.mp hit).elim (body.safe e) (leave.2 e)

theorem end_at (a : Body r image fp tick x f z site) (first : Entered r x) :
    ∃ t, Completed r image fp tick x (f ++ record ((Block.leave site).trace z.cpu)) t := by
  obtain ⟨t,seg,value⟩ := a.finish first (tick + f.length)
  refine ⟨t,⟨f,z,site,a,seg,rfl⟩,value,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add a.bound (Block.trace_bound _ _)

theorem pair (level : r.top = d.top) (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62) (fp fq : BitVec 32)
    (ta tb : Nat) (a : Entered r x) (c : Entered d y)
    (link : r.start.readReg64 .lr = d.start.readReg64 .lr)
    : ∃ f z t, Completed r image fp ta x f z ∧ Completed d image fq tb y f t := by
  obtain ⟨f,u,v,site,west,east⟩ := Body.pair level lm rm mapped fp fq ta tb a.loop c.loop
  obtain ⟨z,p⟩ := end_at west a
  obtain ⟨t,w⟩ := end_at east c
  have eq := site.trace_same (west.ready a) (east.ready c) (west.atEnd.trans east.atEnd.symm)
    (west.active.level.trans (level.trans east.active.level.symm)) link
  rw [← eq] at w
  exact ⟨_,z,t,p,w⟩

#print axioms safe
#print axioms pair
end Completed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
