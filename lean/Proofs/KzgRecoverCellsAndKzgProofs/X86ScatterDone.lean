import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

theorem End.filled (h : End c l v u ys s) :
    Arena.VectorAt l v .extended (byteView s.mem) (Pipeline.filled v ys.toArray) := by
  have size : ys.toArray.size = v.indices.length := by
    rw [List.size_toArray,h.1.count,h.1.table.room.ready.lengths]
  rw [← Pipeline.rowsDone size]
  exact h.1.values

attribute [local irreducible] move

theorem Permit.paired (p : Permit c l v u ys) (q : Permit c l v w ys)
    (sp : u.regs.get .rsp = w.regs.get .rsp) (h : Clear.Empty c l v u ys s) (g : Clear.Empty c l v w ys t) :
    ∃ xs m k, History c s xs m ∧ History c t xs k ∧ End c l v u ys m ∧ End c l v w ys k ∧
      xs.length ≤ 2073 * v.indices.length + 12 := by
  have r := blockPath .init s h.pc h.image (p.init _ h)
  have d := blockPath .init t g.pc g.image (q.init _ g)
  have eq := start_trace s t (h.pc.trans g.pc.symm)
  rw [← eq] at d
  obtain ⟨xs,m,k,one,two,x,y,n⟩ := Scatter.paired p q sp (Nat.zero_le _)
    (s := move .init s) (t := move .init t) (beginLoop h) (beginLoop g)
  refine ⟨_,_,_,one.prepend r,two.prepend d,x,y,?_⟩
  rw [List.length_append]
  have small := lengths .init s
  omega

#print axioms End.filled
#print axioms Permit.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
