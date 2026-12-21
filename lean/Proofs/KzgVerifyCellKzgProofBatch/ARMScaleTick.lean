import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleMulArgs
import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleResult

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)

open BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)
open FrInverse (encodeValue)

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 1380#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  progress : Scaling.Progress l v y es i s.mem
  lt : i < v.commitments.size
  value : residue s.mem (Accumulator.temporary l v).base =
    encodeValue ((y.shifts[i]'(lt.trans_eq progress.source.batch.shifts.symm)) ^ (Fr.ofNat 64))
  index : s.readReg64 .x27 = BitVec.ofNat 64 i
  ptr : s.readReg64 .x28 = (Accumulator.temporary l v).base
  live : s.status = .Running

variable {r : Request c s} {log : Events}
attribute [local irreducible] powered

theorem Visit.tick (h : Visit c l v p y es u i s) (child : PowerRun r log)
    (image : Installed c (powered c s)) : Tick c l v p y es u i (powered c s) := by
  exact ⟨h.resume child,image,h.bank child,h.progress child,h.lt,h.result child,
    (h.counters child).1,(h.counters child).2,(h.saved child).2.2.2.2.2.2.2.2.2.trans h.cursor.live⟩

#print axioms Visit.tick
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
