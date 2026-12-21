import Proofs.KzgRecoverCellsAndKzgProofs.RISCVNumeratorPlan
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetPass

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

abbrev shifted (v : Input) (ys : List CosetEvals) := Transforms.output v ys.toArray .shift

structure Shifted (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (s : CPU) : Prop extends Duplicate.Before .shifted c l v u ys (shifted v ys) s where


theorem afterShift (h : Shift c l v u ys s) {a : Twisted .shift c s} (r : Turn a xs log t) :
    Shifted c l v u ys t := by
  have d := h.toData
  have frame := r.frame d
  have coeff := frame.vector h.data.table.room (by intro e;cases e) rfl h.coeff
  have both : Short.Both l v t.mem (shifted v ys) := ⟨coeff,r.values d⟩
  obtain ⟨_,_,_,root,_,_,_,_,dst,src,_⟩ := r.back.2
  exact ⟨⟨r.core d,r.back.1,both,src.trans h.source,fun _ => dst.trans h.dest,
    fun _ => root.trans d.roots⟩⟩

structure Denominator (c : Context) (l : Layout) (v : Input) (u : CPU)
    (ys : List CosetEvals) (s : CPU) : Prop extends Spectral.Data .denominator l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (Spectral.offset .denominator)
  numerator : VectorAt l v .extended s.mem (shifted v ys)

theorem afterCopy (_h : Shifted c l v u ys s)
    (_r : Duplicate.Run .shifted c l v s xs log t)
    (g : Duplicate.After .shifted c l v u ys (shifted v ys) t) :
    Denominator c l v u ys t := by
  exact ⟨⟨g.toCore,g.dest,g.root rfl,g.values⟩,g.pc,g.both.extended⟩

#print axioms afterShift
#print axioms afterCopy
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.CosetPhase
