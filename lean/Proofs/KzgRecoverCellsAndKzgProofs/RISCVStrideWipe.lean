import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStrideFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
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

open Short (full sparse target)
open Arena (VectorAt)

open Clear (Start Run Rights)

abbrev Z (l : Layout) (v : Input) := (area l v .coefficients).base

theorem enter (a : Rights .coefficients c (Z l v) s) (h : Frame l v u ys s)
    (pc : s.pc = c.base + 656#64) : Start .coefficients c (Z l v) s := by
  refine ⟨pc,a.image,?_,a.rights,a.writable⟩
  rw [h.work,Z,Arena.base];rfl

structure Empty (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (t : CPU) : Prop extends Filled l v u ys 0 t where
  pc : t.pc = c.base + 680#64
  image : Installed c t

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Clear (setup code)
theorem ptr (s : CPU) : (setup .coefficients s).reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [setup,code,execute,ins,lift,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance]

theorem empty (a : Run .coefficients c (Z l v) s xs log t) (h : Frame l v u ys s)
    (limit : t.reg 8 = s.reg 8) :
    Empty c l v u ys t := by
  obtain ⟨keep,pc,dst,data⟩ := a.effect
  have k : Same s t := by
    refine ⟨?_,keep.2.2.2.2.2.2.2.2,limit⟩
    rw [Factors.main,keep.bankEq,a.body.sum.1,ptr];rfl
  obtain ⟨out,values⟩ := Arena.cleared (a := .coefficients) data h.data.table.room rfl
  exact ⟨⟨h.update k out,by rw [Short.sparseZero];exact values,dst⟩,pc,a.image⟩

theorem paired (a : Rights .coefficients c (Z l v) s) (b : Rights .coefficients c (Z l v) t)
    (h : Frame l v u ys s) (k : Frame l v w ys t)
    (pc : s.pc = c.base + 656#64) (other : t.pc = c.base + 656#64)
    (_st : (stack u).body = (stack w).body) :
    ∃ xs log m n, Run .coefficients c (Z l v) s xs log m ∧ Run .coefficients c (Z l v) t xs log n ∧
      Empty c l v u ys m ∧ Empty c l v w ys n := by
  obtain ⟨xs,log,m,n,left,right,i,j⟩ := (enter a h pc).counted (enter b k other)
  exact ⟨xs,log,m,n,left,right,empty left h i,empty right k j⟩

#print axioms enter
#print axioms ptr
#print axioms empty
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
