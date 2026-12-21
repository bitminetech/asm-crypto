import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateStart

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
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

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main)

structure After (b : Block) (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (y : Pipeline.Block) (s : State) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + after b
  both : Both l v s.mem y
  values : VectorAt l v .values s.mem (coeffBlock v)
  source : s.readReg64 .x27 = firstBuffer l v
  dest : s.readReg64 .x28 = workBuffer l v


attribute [local irreducible] setup coeffBlock

theorem Before.finish (h : Before b c l v u ys y s)
    (p : Prepared b c l v s) (r : Result b c l v (setup b s) xs t) :
    After b c l v u ys y t := by
  have room := h.data.table.room
  have copy : Transfer.Copied (firstBuffer l v) (workBuffer l v) 262144 s.mem t.mem := by
    rw [← p.mem]
    rw [r.data]
    exact Transfer.moved (n := 32768) (Short.buffers room) _
  obtain ⟨impact,both,values⟩ := Short.duplicate h.both room copy
  have regs : main t = main s := by
    rw [← p.regs,main,r.keep.bankEq];rfl
  have live : t.status = .Running := by
    have post := (setup_effect c b s h.pc).2.2.2.1
    exact r.keep.2.2.2.2.2.2.2.2.2.trans (post.trans h.live)
  exact ⟨h.toCore.update regs live impact (by decide),r.pc,both,values,r.index.1.trans p.src,r.index.2.trans p.dst⟩

#print axioms Before.finish
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
