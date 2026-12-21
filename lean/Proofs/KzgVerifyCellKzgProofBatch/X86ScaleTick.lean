import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleMulArgs
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleResult

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)

open BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)
open FrInverse (encodeValue)

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1714#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Scaling.Progress l v y es i (byteView s.mem)
  lt : i < v.commitments.size
  value : residue (byteView s.mem) (Accumulator.temporary l v).base =
    encodeValue ((y.shifts[i]'(lt.trans_eq progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64))
  index : Rows.index s = BitVec.ofNat 64 i
  live : s.ms = none

variable {r : Request c s} {log : Events}
attribute [local irreducible] powered

theorem Visit.tick (h : Visit c l v p y es u i s) (child : PowerRun r log)
    (image : Installed c (powered c s)) : Tick c l v p y es u i (powered c s) := by
  refine ⟨h.resume child,image,h.bank child,h.progress child,h.lt,h.result child,
    ?_,(h.saved child).2.2.2.2.2.2.2.trans h.cursor.live⟩
  have eq := h.cursor.bank.room.localWord (h.localFrame child) 104 (by decide)
  have ptr := (h.saved child).1.trans h.cursor.bank.sp
  rw [Rows.index,Rows.addr,ptr,byteView_read64]
  refine eq.trans ?_
  rw [← h.cursor.idx,Rows.index,Rows.addr,h.cursor.bank.sp,byteView_read64];simp

#print axioms Visit.tick
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
