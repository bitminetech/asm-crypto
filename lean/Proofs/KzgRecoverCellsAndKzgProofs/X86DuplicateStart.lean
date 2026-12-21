import Proofs.KzgRecoverCellsAndKzgProofs.X86DuplicateArgs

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

abbrev width := 262144
abbrev Result (b : Block) (c : Context) (l : Layout) (v : Input) :=
  Move.Result (site b) c (firstBuffer l v) (workBuffer l v) width
abbrev Cursor (b : Block) (c : Context) (l : Layout) (v : Input) :=
  Move.Cursor (site b) c (firstBuffer l v) (workBuffer l v) width

structure Rights (b : Block) (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  image : Installed c s
  grants : Grants c b s
  df : s.flags.df = false
  copy : Move.Rights c (firstBuffer l v) (workBuffer l v) width (setup b s)

attribute [local irreducible] setup

structure Prepared (b : Block) (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  cursor : Cursor b c l v (setup b s)
  regs : main (setup b s) = main s
  mem : (setup b s).mem = s.mem

theorem Before.prepare (h : Before b c l v u ys y s) (a : Rights b c l v s) :
    Prepared b c l v s := by
  obtain ⟨base,m,pc,live,df,src,dst,n⟩ := setup_effect c b s h.live h.pc
  have image : Installed c (setup b s) := by
    rw [setup]
    exact Blocks.keep (replay b s h.pc a.image a.grants) a.image
  refine ⟨⟨pc,image,live.trans h.live,df.trans a.df,n,?_,?_⟩,base,m⟩
  · rw [src,h.work,firstBuffer,Arena.base];rfl
  · rw [dst,h.work,workBuffer,Arena.base];rfl

theorem Before.paired (h : Before b c l v u ys y s) (k : Before b c l v w ys y t)
    (a : Rights b c l v s) (d : Rights b c l v t) (_st : (stack u).body = (stack w).body) :
    ∃ xs m n, Result b c l v (setup b s) xs m ∧ Result b c l v (setup b t) xs n := by
  have first := h.prepare a
  have second := k.prepare d
  exact first.cursor.paired second.cursor (Short.buffers h.data.table.room) a.copy d.copy

#print axioms Before.prepare
#print axioms Before.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
