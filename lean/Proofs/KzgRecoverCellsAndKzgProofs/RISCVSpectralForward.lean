import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralPass

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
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

open Transforms (Step Matches input output)
open Arena (VectorAt)
open Duplicate (Core)
open Crypto.Kzg.Fft (Request)
open Crypto.Kzg.Fft.RISCV64 (layoutAt request SameCaller instructionBound Call)
variable {b : Step}

attribute [local irreducible] args launch

open Short (Both workBuffer firstBuffer)

abbrev Copied (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) :=
  Duplicate.After .forward c l v u ys (Arena.permuted v ys.toArray) s

theorem forwardInput (h : Copied c l v u ys s) : Data .forward l v u ys s := by
  refine ⟨h.toCore,h.dest,?_,h.values⟩
  simp only [table,h.work,Arena.base,Arena.offset]

structure Evaluated (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) :
    Prop extends Core l v u ys s where
  pc : s.pc = c.base + 788#64
  both : Both l v s.mem (Arena.permuted v ys.toArray)
  eval : VectorAt l v .values s.mem (Transforms.output v ys.toArray .forward)
  source : s.reg 25 = firstBuffer l v
  dest : s.reg 24 = workBuffer l v
  root : s.reg 19 = (area l v .roots).base

theorem Pass.forward {a : Plain .forward c s} (p : Pass a xs log t) (h : Copied c l v u ys s) :
    Evaluated c l v u ys t := by
  have d := forwardInput h
  have frame := p.frame d
  have room := h.data.table.room
  have both : Both l v t.mem (Arena.permuted v ys.toArray) :=
    ⟨frame.vector room (by intro e; cases e) rfl h.both.coeff,
     frame.vector room (by intro e; cases e) rfl h.both.extended⟩
  obtain ⟨_,_,_,root,_,_,_,_,dst,src,_⟩ := p.back.2
  exact ⟨p.core d,p.back.1,both,p.values d,src.trans h.source,dst.trans h.dest,root.trans d.roots⟩

#print axioms forwardInput
#print axioms Pass.forward
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
