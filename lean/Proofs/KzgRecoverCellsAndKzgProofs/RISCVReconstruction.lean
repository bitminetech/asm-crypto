import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDivisionPlan

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Reconstruction
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Spectral (Twisted Turn)
open Transforms (Step)
open Numerator (Shift)
open Arena (VectorAt)
open Short (coeffBlock workBuffer)
open Duplicate (Core)

structure Polynomial (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (s : CPU) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + 1088
  buffer : VectorAt l v .extended s.mem (Transforms.output v ys.toArray .restore)
  roots : s.reg 19 = (area l v .roots).base

theorem finished (h : PointLoop.Head .quotient c l v u ys 8192 s) {a : Twisted .restore c s}
    (run : Turn a xs log t) : Polynomial c l v u ys t := by
  have d : Spectral.Data .restore l v u ys s := h.next
  obtain ⟨_,_,_,root,_⟩ := run.back.2
  exact ⟨run.core d,run.back.1,run.values d,root.trans d.roots⟩

#print axioms finished
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Reconstruction
