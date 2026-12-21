import Proofs.KzgRecoverCellsAndKzgProofs.X86PointBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

def source (l : Layout) (v : Input) := (area l v (temp false)).base
def target (l : Layout) (v : Input) (i : Nat) := (Pointwise.target l v i).base

structure Produced (p : Stage) (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (i : Nat) (s : Cpu) : Prop extends StateAt p l v u ys i s where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset p .prepare)
  value : ∀ hi : i < 8192, residue (byteView s.mem) (source l v) =
    encodeValue (Pointwise.term v ys.toArray p i hi)

theorem Head.produced (h : Head p c l v u ys i s) (hi : i < 8192)
    {j : Products.Site p c s} (run : Products.Ran j xs log t) : Produced p c l v u ys i t := by
  obtain ⟨value,f⟩ := run.store h.bound hi h.buffers
  have buf := h.buffers.scratch h.data.table.room f
  refine ⟨h.effect run.back.2 f (by decide) buf,?_,fun _ => value⟩
  cases p <;> exact run.back.1

def CopyAccess (c : Context) (s : Cpu) := Installed c s ∧ ProductCopy.Ready c s ProductCopy.moves

abbrev At (p : Stage) (c : Context) (l : Layout) (v : Input) (i : Nat) (s : Cpu) :=
  ProductCopy.At p c (source l v) (target l v i) s

attribute [local irreducible] move

theorem Produced.ready (h : Produced p c l v u ys i s)
    (rights : CopyAccess c (move p .prepare s)) :
    At p c l v i (move p .prepare s) := by
  obtain ⟨keep,_,pc,src,dst⟩ := prepared p s h.live
  have ptr : s.regs.get .r13 + 262144#64 = (area l v .extended).base := by
    rw [h.work,Arena.base];rfl
  refine ⟨?_,rights.1,?_,?_,?_,rights.2⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    cases p <;> rfl
  · rw [h.work] at src
    exact src.trans (by unfold source;rw [Short.temp_base];rfl)
  · rw [ptr,h.iter,Pointwise.address] at dst
    exact dst
  · exact keep.2.2.2.2.2.2.2.trans h.live

#print axioms Head.produced
#print axioms Produced.ready
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
