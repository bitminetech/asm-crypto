import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetShift

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.CosetPhase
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

structure Divisor (c : Context) (l : Layout) (v : Input) (u : CPU)
    (ys : List CosetEvals) (s : CPU) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + 962
  numerator : VectorAt l v .extended s.mem (shifted v ys)
  denominator : VectorAt l v .values s.mem (Transforms.output v ys.toArray .denominator)
  roots : s.reg 19 = (area l v .roots).base
  dest : s.reg 24 = (area l v .values).base

theorem afterDenominator (h : Denominator c l v u ys s) {a : Twisted .denominator c s}
    (r : Turn a xs log t) : Divisor c l v u ys t := by
  have d := h.toData
  have num := (r.frame d).vector h.data.table.room (by intro e;cases e) rfl h.numerator
  obtain ⟨_,_,_,root,_,_,_,_,dst,_⟩ := r.back.2
  exact ⟨r.core d,r.back.1,num,r.values d,root.trans d.roots,dst.trans d.vals⟩

#print axioms afterDenominator
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.CosetPhase
