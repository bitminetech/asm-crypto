import Proofs.KzgRecoverCellsAndKzgProofs.ARMDuplicateArgs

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

abbrev width := 16384
abbrev Result (b : Block) (c : Context) (l : Layout) (v : Input) :=
  Move.Result (site b) c (firstBuffer l v) (workBuffer l v) width
abbrev Cursor (b : Block) (c : Context) (l : Layout) (v : Input) :=
  Move.Cursor (site b) c (firstBuffer l v) (workBuffer l v) width

structure Rights (b : Block) (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  image : Installed c s
  grants : Grants c b s
  copy : Move.supply (site b) width (setup b s)

attribute [local irreducible] setup

structure Prepared (b : Block) (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  cursor : Cursor b c l v (setup b s)
  regs : main (setup b s) = main s
  mem : (setup b s).mem = s.mem
  src : (setup b s).readReg64 .x27 = firstBuffer l v
  dst : (setup b s).readReg64 .x28 = workBuffer l v

theorem Before.prepare (h : Before b c l v u ys y s) (a : Rights b c l v s) :
    Prepared b c l v s := by
  obtain ⟨base,m,pc,live,saved,result,src,dst,n⟩ := setup_effect c b s h.pc
  have image : Installed c (setup b s) := by
    rw [setup]
    exact Blocks.keep (replay b s h.pc a.image a.grants) a.image
  have eq : out b s = workBuffer l v := by
    cases b
    · rw [out,h.work,workBuffer,Arena.base];rfl
    · exact h.dest rfl
  refine ⟨?_,base,m,saved.trans h.source,result.trans eq⟩
  refine ⟨pc,image,live.trans h.live,?_,?_,?_,Short.buffers h.data.table.room⟩
  · cases b <;> exact src.trans h.source
  · cases b <;> exact dst.trans eq
  · cases b <;> simp only [site,Move.left,n] <;> rfl

theorem Before.paired (h : Before b c l v u ys y s) (k : Before b c l v w ys y t)
    (a : Rights b c l v s) (d : Rights b c l v t) (st : (stack u).body = (stack w).body) :
    ∃ xs m n, Result b c l v (setup b s) xs m ∧ Result b c l v (setup b t) xs n := by
  have first := h.prepare a
  have second := k.prepare d
  exact first.cursor.paired second.cursor a.copy d.copy
    ((congrArg Prod.fst first.regs).trans (h.sp.trans (st.trans (k.sp.symm.trans (congrArg Prod.fst second.regs).symm))))

#print axioms Before.prepare
#print axioms Before.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Duplicate
