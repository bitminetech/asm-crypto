import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.BlsHashToG2Point.RISCV64.Stages (exclusive_cell)
open Crypto.Kzg.Interpolate.RISCV64 (FullCall FullEnvironment fullScope scope full_held narrow)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
open Crypto.BlsClearCofactor.RISCV64 (Included)
open Entrance.Integrate (target Request entered)
local notation "Interp" => Crypto.Kzg.Interpolate.RISCV64.Native
local notation "mask" => Crypto.Kzg.Interpolate.RISCV64.retained
variable {base : Addr} {c : FullCall base} {schedule : FullEnvironment base c.cpu}
  {env : Ambient ctx.parent} {m n : Machine} {x z : CPU} {tick : Nat}
open Entrance (stack)
variable {a : Values} {poly : Array CosetEvals} {i : Nat}

open Entrance.Integrate (BatchSupply Cursor Loop History)
variable {first last y : CPU}

theorem rowPrefix (accept : Contains child (Interpolating ctx))
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Decoder ctx))
    (d : BatchSupply ctx.parent.protected ctx.place l v p a poly u first)
    (b : BatchSupply ctx.parent.protected ctx.place l v p a poly w last)
    (same : stack u = stack w)
    (left : Cursor ctx.place l v p a poly u 0 first) (right : Cursor ctx.place l v p a poly w 0 last)
    (g : Rights ctx first) (k : Rights ctx last) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m first x) (ly : Live ctx.parent n last y)
    (j : Nat) (bound : j ≤ v.commitments.size) :
    ∃ log s t, History ctx.parent.protected ctx.place l v p a poly u first j s log ∧
      History ctx.parent.protected ctx.place l v p a poly w last j t log ∧
      Together ctx child env other tick m first x n last y (nativeEvents log) s t := by
  induction j with
  | zero => exact ⟨_,_,_,.start left,.start right,Together.start env other tick g k lx ly⟩
  | succ j ih =>
    obtain ⟨prior,s,t,h,f,_,_,_,_,va,vb⟩ := ih (Nat.le_of_succ_le bound)
    obtain ⟨_,_,one⟩ := d.rights h bound
    obtain ⟨_,_,two⟩ := b.rights f bound
    obtain ⟨log,_,_,L,R,both⟩ :=
      rowPair accept mul add one two same va.rights vb.rights env other _ va.live vb.live
    refine ⟨_,_,_,.step h L,.step f R,?_⟩
    simpa only [nativeEvents,List.map_append] using Together.append va vb both

theorem integrate (accept : Contains child (Interpolating ctx))
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Decoder ctx))
    (d : BatchSupply ctx.parent.protected ctx.place l v p a poly u first)
    (b : BatchSupply ctx.parent.protected ctx.place l v p a poly w last)
    (same : stack u = stack w)
    (left : Cursor ctx.place l v p a poly u 0 first) (right : Cursor ctx.place l v p a poly w 0 last)
    (g : Rights ctx first) (k : Rights ctx last) (env other : Ambient ctx.parent) (tick : Nat)
    (lx : Live ctx.parent m first x) (ly : Live ctx.parent n last y) :
    ∃ log s t, Loop ctx.parent.protected ctx.place l v p a poly u first log s ∧
      Loop ctx.parent.protected ctx.place l v p a poly w last log t ∧
      Together ctx child env other tick m first x n last y (nativeEvents log) s t := by
  obtain ⟨_,_,_,h,f,both⟩ :=
    rowPrefix accept mul add d b same left right g k env other tick lx ly _ (Nat.le_refl _)
  obtain ⟨tail,L,R,len⟩ := h.cursor.pair f.cursor same
  refine ⟨_,_,_,.finish h L len,.finish f R len,?_⟩
  simpa only [nativeEvents,List.map_append] using both.finish L R

#print axioms rowPrefix
#print axioms integrate
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
