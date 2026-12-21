import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterReverse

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

open Arena (VectorAt permuted Roots Reduced)
open Transform (First Second Reversal Natural launch)
attribute [local irreducible] launch Transform.args Pipeline.filled permuted

structure Tables (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (s : Cpu) : Prop extends Parsed l v u ys s where
  pc : s.rip = c.base + 370#64
  roots : Roots l v (byteView s.mem)
  values : VectorAt l v .extended (byteView s.mem) (permuted v ys.toArray)
  reduced : Reduced l v (byteView s.mem)

theorem Extended.tables (h : Extended c l v u ys s) {j : First .small c s}
    (r : Natural j xs tr t) : Tables c l v u ys t := by
  have frame := r.frame h.toHeld
  have room := h.table.room
  exact ⟨r.parsed h.toParsed,r.back.1,frame.roots room (by decide) h.roots,
    frame.vector room (a := .extended) (by decide) rfl h.values,r.table h.toHeld⟩

theorem End.paired (h : End c l v u ys s) (g : End c l v w ys t)
    (a : Second c s) (b : Second c t) (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ xs tr m k, Reversal a xs tr m ∧ Reversal b xs tr k ∧
      Extended c l v u ys m ∧ Extended c l v w ys k := by
  obtain ⟨xs,tr,m,k,r,d⟩ := a.pair b (h.1.toHeld.stackEq g.1.toHeld sp)
    (h.1.toHeld.bindings.work.trans g.1.toHeld.bindings.work.symm)
  exact ⟨xs,tr,m,k,r,d,h.extension r,g.extension d⟩

theorem Extended.paired (h : Extended c l v u ys s) (g : Extended c l v w ys t)
    (a : First .small c s) (b : First .small c t) (sp : u.regs.get .rsp = w.regs.get .rsp) :
    ∃ xs tr m k, Natural a xs tr m ∧ Natural b xs tr k ∧
      Tables c l v u ys m ∧ Tables c l v w ys k := by
  obtain ⟨xs,tr,m,k,r,d⟩ := a.pair b (h.toHeld.stackEq g.toHeld sp)
    (h.toHeld.bindings.work.trans g.toHeld.bindings.work.symm)
  exact ⟨xs,tr,m,k,r,d,h.tables r,g.tables d⟩

#print axioms Extended.tables
#print axioms End.paired
#print axioms Extended.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
