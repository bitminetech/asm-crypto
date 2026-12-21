import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleMulArgs
import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleResult

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)

open BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)
open FrInverse (encodeValue)

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = c.base + 1084#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Scaling.Progress l v y es i s.mem
  lt : i < v.commitments.size
  value : residue s.mem (Accumulator.temporary l v).base =
    encodeValue ((y.shifts[i]'(lt.trans_eq progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64))
  index : s.reg 25 = BitVec.ofNat 64 i
  ptr : s.reg 26 = (Accumulator.temporary l v).base


variable {r : Request c s} {log : Events}
attribute [local irreducible] powered

theorem Visit.tick (h : Visit c l v p y es u i s) (child : PowerRun r log)
    (image : Installed c (powered c s)) : Tick c l v p y es u i (powered c s) := by
  exact ⟨h.resume child,image,h.bank child,h.progress child,h.lt,h.result child,
    (h.counters child).1,(h.counters child).2⟩

#print axioms Visit.tick
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
