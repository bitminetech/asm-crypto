import Proofs.KzgRecoverCellsAndKzgProofs.X86DuplicateStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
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

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main)

structure After (b : Block) (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (y : Pipeline.Block) (s : Cpu) : Prop extends Core l v u ys s where
  pc : s.rip = c.base + after b
  both : Both l v (byteView s.mem) y
  values : VectorAt l v .values (byteView s.mem) (coeffBlock v)


attribute [local irreducible] setup coeffBlock

theorem Before.finish (h : Before b c l v u ys y s)
    (p : Prepared b c l v s) (r : Result b c l v (setup b s) xs t) :
    After b c l v u ys y t := by
  have room := h.data.table.room
  have copy : Transfer.Copied (firstBuffer l v) (workBuffer l v) 262144 (byteView s.mem) (byteView t.mem) := by
    rw [← p.mem]
    exact r.data
  obtain ⟨impact,both,values⟩ := Short.duplicate h.both room copy
  have regs : main t = main s := by
    rw [← p.regs,main,r.keep.bankEq];rfl
  have live : t.ms = none := by
    have post := (setup_effect c b s h.live h.pc).2.2.2.1
    exact r.keep.2.2.2.2.2.2.2.trans (post.trans h.live)
  exact ⟨h.toCore.update regs live impact (by decide),r.pc,both,values⟩

#print axioms Before.finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
