import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointStore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

abbrev Copy (p : Stage) (c : Context) (l : Layout) (v : Input) (i : Nat)
    (s : CPU) (log : Log) (t : CPU) :=
  ProductCopy.Result p c (source l v) (target l v i) 4 s log t

attribute [local irreducible] move

theorem Produced.copied (h : Produced p c l v u ys i s) (hi : i < 8192)
    (copy : Copy p c l v i (move p .prepare s) log t) :
    Advanced p l v u ys i t ∧ t.pc = c.base + BitVec.ofNat 64 (offset p .next) := by
  obtain ⟨k,m,_⟩ := prepared p s
  have prep := h.same k m
  have value : residue (move p .prepare s).mem (source l v) =
      encodeValue (Pointwise.term v ys.toArray p i hi) := by rw [m];exact h.value hi
  have data : Transfer.Copied (source l v) (target l v i) 32 (move p .prepare s).mem t.mem := by
    rw [copy.data]
    exact Transfer.moved (n := 4) (Pointwise.fits h.data.table.room hi true) _
  have fixed : Keep (move p .prepare s) t := by
    obtain ⟨a,b,c,d,e,f,g,h,i⟩ := copy.keep
    exact ⟨a,b,c,d,e,f,g,h,i,copy.index.1,copy.index.2.1,copy.index.2.2.1,copy.index.2.2.2⟩
  refine ⟨prep.wrote hi fixed value data,?_⟩
  cases p <;> exact copy.pc

theorem Produced.pair (h : Produced p c l v u ys i s) (g : Produced p c l v w ys i t)
    (_hi : i < 8192) (_top : (stack u).body = (stack w).body)
    (a : CopyAccess c (move p .prepare s)) (b : CopyAccess c (move p .prepare t)) :
    events p .prepare s = events p .prepare t ∧
    ∃ log r z, Copy p c l v i (move p .prepare s) log r ∧ Copy p c l v i (move p .prepare t) log z := by
  refine ⟨prepare_trace p s t (h.pc.trans g.pc.symm),?_⟩
  exact (h.ready a).paired (g.ready b) a.2 b.2

#print axioms Produced.copied
#print axioms Produced.pair
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
