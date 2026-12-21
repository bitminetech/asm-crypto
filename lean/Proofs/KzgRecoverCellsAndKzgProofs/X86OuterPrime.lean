import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterSeed

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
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


def literal (c : Context) := c.base + 4968#64

structure Primed (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals) (s : Cpu) : Prop
    extends StateAt l v u ys s where
  length : s.mem.readSize .q (s.regs.get .rsp + 24#64) = BitVec.ofNat 64 (absent v).size

structure Seed (c : Context) (s : Cpu) : Prop extends Access c .seed s where

abbrev StartArgs (c : Context) (l : Layout) (v : Input) (s : Cpu) :=
  Args c .one (literal c) (digit l v 0).base s

attribute [local irreducible] run

theorem Seed.prime (_a : Seed c s) (h : Scan.End c l v u ys s) :
    Primed l v u ys (run .seed s) ∧ StartArgs c l v (run .seed s) := by
  have init := StateAt.start h
  have ptr : s.regs.get .r13 + 1576960#64 = (area l v .short).base := by
    rw [init.work,Arena.base];rfl
  have number : s.regs.get .r8 = BitVec.ofNat 64 (absent v).size := by
    rw [← h.list.2,BitVec.ofNat_toNat];simp
  obtain ⟨same,m,src,dst,pc⟩ := seed s init.live
  have core := (init.store same 24 (by decide) _ m).1
  refine ⟨⟨core,?_⟩,⟨?_,?_,dst.trans (ptr.trans (Short.first l v))⟩⟩
  · rw [m,same.sp,Crypto.X86_64.read64_write64,number]
  · rw [pc,h.2,BitVec.add_assoc];rfl
  · change (run .seed s).regs.get .rcx = _
    rw [src,h.2,BitVec.add_assoc];rfl

#print axioms Seed.prime
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
