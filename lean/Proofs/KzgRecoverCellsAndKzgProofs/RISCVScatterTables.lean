import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterReverse

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : CPU} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

open Arena (VectorAt permuted Roots Reduced)
open Transform (First Second Reversal Natural launch)
attribute [local irreducible] launch Transform.args Pipeline.filled permuted

structure Tables (c : Context) (l : Layout) (v : Input) (u : CPU) (ys : List CosetEvals)
    (s : CPU) : Prop extends Parsed l v u ys s where
  ext : s.reg 26 = (area l v .extended).base
  pc : s.pc = c.base + 322#64
  roots : Roots l v s.mem
  values : VectorAt l v .extended s.mem (permuted v ys.toArray)
  reduced : Reduced l v s.mem

theorem Extended.tables (h : Extended c l v u ys s) {j : First .small c s}
    (r : Natural j xs tr t) : Tables c l v u ys t := by
  have frame := r.frame h.toHeld
  have room := h.table.room
  exact ⟨r.parsed h.toParsed,r.extension_ptr.trans h.ext,r.back.1,frame.roots room (by decide) h.roots,
    frame.vector room (a := .extended) (by decide) rfl h.values,r.table h.toHeld⟩

theorem End.paired (h : End c l v u ys s) (g : End c l v w ys t)
    (a : Second c s) (b : Second c t) (sp : u.reg 2 = w.reg 2) :
    ∃ xs tr m k, Reversal a xs tr m ∧ Reversal b xs tr k ∧
      Extended c l v u ys m ∧ Extended c l v w ys k := by
  obtain ⟨xs,tr,m,k,r,d⟩ := a.pair b (h.1.toHeld.stackEq g.1.toHeld sp)
    (h.1.toHeld.bindings.work.trans g.1.toHeld.bindings.work.symm) (h.ptr.trans g.ptr.symm)
  exact ⟨xs,tr,m,k,r,d,h.extension r,g.extension d⟩

theorem Extended.paired (h : Extended c l v u ys s) (g : Extended c l v w ys t)
    (a : First .small c s) (b : First .small c t) (sp : u.reg 2 = w.reg 2) :
    ∃ xs tr m k, Natural a xs tr m ∧ Natural b xs tr k ∧
      Tables c l v u ys m ∧ Tables c l v w ys k := by
  obtain ⟨xs,tr,m,k,r,d⟩ := a.pair b (h.toHeld.stackEq g.toHeld sp)
    (h.toHeld.bindings.work.trans g.toHeld.bindings.work.symm)
  exact ⟨xs,tr,m,k,r,d,h.tables r,g.tables d⟩

#print axioms Extended.tables
#print axioms End.paired
#print axioms Extended.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
