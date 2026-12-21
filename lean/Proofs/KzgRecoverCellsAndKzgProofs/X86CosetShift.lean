import Proofs.KzgRecoverCellsAndKzgProofs.X86NumeratorPlan
import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetPass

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

abbrev shifted (v : Input) (ys : List CosetEvals) := Transforms.output v ys.toArray .shift

structure Shifted (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (s : Cpu) : Prop extends Duplicate.Before .shifted c l v u ys (shifted v ys) s where
  roots : s.regs.get .rbp = (area l v .roots).base

theorem afterShift (h : Shift c l v u ys s) {a : Twisted .shift c s} (r : Turn a xs log t) :
    Shifted c l v u ys t := by
  have d := h.toData
  have frame := r.frame d
  have coeff := frame.vector h.data.table.room (by intro e;cases e) rfl h.coeff
  have both : Short.Both l v (byteView t.mem) (shifted v ys) := ⟨coeff,r.values d⟩
  obtain ⟨_,_,root,_⟩ := r.back.2
  exact ⟨⟨r.core d,r.back.1,both⟩,root.trans d.roots⟩

structure Denominator (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (s : Cpu) : Prop extends Spectral.Data .denominator l v u ys s where
  pc : s.rip = c.base + BitVec.ofNat 64 (Spectral.offset .denominator)
  numerator : VectorAt l v .extended (byteView s.mem) (shifted v ys)

private theorem preserved (s : Cpu) (live : s.ms = none) :
    (Duplicate.setup .shifted s).regs.get .rbp = s.regs.get .rbp := by
  simp only [Duplicate.setup,Duplicate.code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [step_lea,step_mov_reg_imm]
  simp (config := {decide := true}) [Regs.get_set_ne]

theorem afterCopy (h : Shifted c l v u ys s)
    (r : Duplicate.Run .shifted c l v s xs log t)
    (g : Duplicate.After .shifted c l v u ys (shifted v ys) t) :
    Denominator c l v u ys t := by
  have roots := r.result.keep.2.2.1.trans ((preserved s h.live).trans h.roots)
  refine ⟨⟨g.toCore,?_,roots,g.values⟩,g.pc,g.both.extended⟩
  change t.regs.get .r13 + 1048576#64 = (area l v .values).base
  rw [g.work,Arena.base];rfl

#print axioms afterShift
#print axioms afterCopy
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.CosetPhase
