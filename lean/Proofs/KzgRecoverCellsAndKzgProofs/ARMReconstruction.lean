import Proofs.KzgRecoverCellsAndKzgProofs.ARMDivisionPlan

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Reconstruction
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Spectral (Twisted Turn)
open Transforms (Step)
open Numerator (Shift)
open Arena (VectorAt)
open Short (coeffBlock workBuffer)
open Duplicate (Core)

structure Polynomial (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + 1048
  buffer : VectorAt l v .extended s.mem (Transforms.output v ys.toArray .restore)
  ext : s.readReg64 .x26 = (area l v .extended).base

theorem finished (h : PointLoop.Head .quotient c l v u ys 8192 s) {a : Twisted .restore c s}
    (run : Turn a xs log t) : Polynomial c l v u ys t := by
  have d : Spectral.Data .restore l v u ys s := h.next
  obtain ⟨_,_,_,_,_,_,_,_,ext,_⟩ := run.back.2
  exact ⟨run.core d,run.back.1,run.values d,ext.trans d.vals⟩

#print axioms finished
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Reconstruction
