import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterSeed

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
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


def literal (c : Context) := c.base + (-6832#64)

structure Primed (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals) (s : CPU) : Prop
    extends StateAt l v u ys s where
  length : s.reg 8 = BitVec.ofNat 64 (absent v).size
  short : s.reg 24 = (area l v .short).base
  missing : s.reg 27 = (area l v .missing).base

structure Seed (c : Context) (s : CPU) : Prop extends Access c .seed s where

structure StartArgs (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop where
  pc : s.pc = c.base + 402#64
  src : s.reg 29 = literal c
  dst : s.reg 30 = (digit l v 0).base
  count : s.reg 7 = 4#64

attribute [local irreducible] run

theorem Seed.prime (_a : Seed c s) (h : Scan.End c l v u ys s) :
    Primed l v u ys (run .seed s) ∧ StartArgs c l v (run .seed s) := by
  have init := StateAt.start h
  have ptr : s.reg 20 + 1576960#64 = (area l v .short).base := by
    rw [init.work,Arena.base];rfl
  have number : s.reg 8 = BitVec.ofNat 64 (absent v).size := by
    rw [← h.list.2,BitVec.ofNat_toNat];simp
  obtain ⟨main,len,base,m,short,src,dst,n,pc⟩ := seed s
  have core : StateAt l v u ys (run .seed s) := by
    apply init.change (a := .short) main trivial _ (.inl rfl)
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨⟨core,len.trans number,short.trans ptr,base.trans h.1.base⟩,
    ⟨?_,?_,dst.trans (ptr.trans (Short.first l v)),n⟩⟩
  · rw [pc,h.2,BitVec.add_assoc];rfl
  · rw [src,h.2,BitVec.add_assoc];rfl

#print axioms Seed.prime
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
