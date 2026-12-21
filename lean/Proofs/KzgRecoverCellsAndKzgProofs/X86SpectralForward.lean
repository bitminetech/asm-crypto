import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralPass

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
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

open Transforms (Step Matches input output)
open Arena (VectorAt)
open Duplicate (Core)
open Crypto.Kzg.Fft (Request)
open Crypto.Kzg.Fft.X86_64 (layoutAt request SameCaller instructionBound Caller)
variable {b : Step}

attribute [local irreducible] args launch

open Short (Both workBuffer firstBuffer)

abbrev Copied (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :=
  Duplicate.After .forward c l v u ys (Arena.permuted v ys.toArray) s

theorem forwardInput (h : Copied c l v u ys s) : Data .forward l v u ys s := by
  refine ⟨h.toCore,?_,?_,h.values⟩
  · change s.regs.get .r13 + 1048576#64 = (area l v .values).base
    rw [h.work,Arena.base]
    rfl
  simp only [table,h.work,Arena.base,Arena.offset]

structure Evaluated (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) :
    Prop extends Core l v u ys s where
  pc : s.rip = c.base + 926#64
  both : Both l v (byteView s.mem) (Arena.permuted v ys.toArray)
  eval : VectorAt l v .values (byteView s.mem) (Transforms.output v ys.toArray .forward)

theorem Pass.forward {a : Plain .forward c s} (p : Pass a xs log t) (h : Copied c l v u ys s) :
    Evaluated c l v u ys t := by
  have d := forwardInput h
  have frame := p.frame d
  have room := h.data.table.room
  have both : Both l v (byteView t.mem) (Arena.permuted v ys.toArray) :=
    ⟨frame.vector room (by intro e; cases e) rfl h.both.coeff,
     frame.vector room (by intro e; cases e) rfl h.both.extended⟩
  exact ⟨p.core d,p.back.1,both,p.values d⟩

#print axioms forwardInput
#print axioms Pass.forward
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
