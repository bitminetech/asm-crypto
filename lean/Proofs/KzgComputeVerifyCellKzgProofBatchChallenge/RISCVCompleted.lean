import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVFinish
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

structure Completed (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) (f : Record) (t : Point) : Prop where
  path : ∃ g z site, Body r image tick x g z site ∧
    Segment r (tick + g.length) z ((Block.leave site).trace z.cpu) t ∧
    f = g ++ record ((Block.leave site).trace z.cpu)
  value : Result r.start t.cpu b q fixed
  bound : f.length ≤ bodyBudget r image + 32

namespace Completed

theorem safe (done : Completed r image tick x f t) :
    Iteration.Safe (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,body,leave,rfl⟩ := done.path
  intro e hit
  exact (List.mem_append.mp hit).elim (body.safe e) (Iteration.of_baseline leave.2.1 e)

theorem end_at (a : Body r image tick x f z site) (first : Entered r x) :
    ∃ t, Completed r image tick x (f ++ record ((Block.leave site).trace z.cpu)) t := by
  obtain ⟨t,seg,value⟩ := a.finish first (tick + f.length)
  refine ⟨t,⟨f,z,site,a,seg,rfl⟩,value,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add a.bound (Block.trace_bound _ _)

theorem pair (level : r.top = d.top) (lm : ChildImages r image) (rm : ChildImages d image)
    (mapped : b.scratch.bytes ≤ 2^62)
    (ta tb : Nat) (a : Entered r x) (c : Entered d y)
    : ∃ f z t, Completed r image ta x f z ∧ Completed d image tb y f t := by
  obtain ⟨f,u,v,site,west,east⟩ := Body.pair level lm rm mapped ta tb a.loop c.loop
  obtain ⟨z,p⟩ := end_at west a
  obtain ⟨t,w⟩ := end_at east c
  have eq := site.trace_same (west.ready a) (east.ready c) (west.atEnd.trans east.atEnd.symm)
    (west.active.level.trans (level.trans east.active.level.symm))
  rw [← eq] at w
  exact ⟨_,z,t,p,w⟩

#print axioms safe
#print axioms pair
end Completed
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
