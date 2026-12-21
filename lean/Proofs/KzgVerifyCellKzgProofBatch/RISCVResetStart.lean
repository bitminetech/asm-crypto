import Proofs.KzgVerifyCellKzgProofBatch.InterpolationSpace
import Proofs.KzgVerifyCellKzgProofBatch.RISCVResetSetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Table (Prefix)
open Accumulator (area)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : CPU} {log : Events}

structure Start (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u s : CPU) : Prop where
  prior : Shift.Done c l v p y u s
  rights : Grants c .setup s
  grants : supply c 256 (setup s)

attribute [local irreducible] setup

theorem Start.path (h : Start c l v p y u s) :
    Path c s (observations (code .setup) s) (setup s) := by
  unfold setup
  exact replay .setup s h.prior.pc h.prior.image h.rights

theorem Start.cursor (h : Start c l v p y u s) :
    Cursor c (area l v).base 256 (setup s) := by
  obtain ⟨_,_,dst,count,_,pc⟩ := setup_effect s
  refine ⟨?_,Blocks.keep h.path h.prior.image,?_,?_⟩
  · rw [pc,h.prior.pc,BitVec.add_assoc]; rfl
  · rw [dst,h.prior.bank.work,Accumulator.base]; rfl
  · rw [count]; rfl

#print axioms Start.path
#print axioms Start.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Reset
