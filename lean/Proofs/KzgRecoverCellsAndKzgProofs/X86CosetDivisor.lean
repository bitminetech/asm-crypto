import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetShift

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.CosetPhase
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Spectral (Twisted Turn)
open Transforms (Step)
open Numerator (Shift)
open Arena (VectorAt)
open Short (coeffBlock workBuffer)
open Duplicate (Core)

structure Divisor (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (s : Cpu) : Prop extends Core l v u ys s where
  pc : s.rip = c.base + 1148
  numerator : VectorAt l v .extended (byteView s.mem) (shifted v ys)
  denominator : VectorAt l v .values (byteView s.mem) (Transforms.output v ys.toArray .denominator)
  roots : s.regs.get .rbp = (area l v .roots).base

theorem afterDenominator (h : Denominator c l v u ys s) {a : Twisted .denominator c s}
    (r : Turn a xs log t) : Divisor c l v u ys t := by
  have d := h.toData
  have num := (r.frame d).vector h.data.table.room (by intro e;cases e) rfl h.numerator
  obtain ⟨_,_,root,_⟩ := r.back.2
  exact ⟨r.core d,r.back.1,num,r.values d,root.trans d.roots⟩

#print axioms afterDenominator
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.CosetPhase
