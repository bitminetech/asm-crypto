import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterDone
import Proofs.KzgRecoverCellsAndKzgProofs.Extension

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 250000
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

open Arena (VectorAt permuted Roots)
open Transform (Second Reversal launch)
attribute [local irreducible] launch Transform.args Pipeline.filled permuted

structure Extended (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (s : Cpu) : Prop extends Parsed l v u ys s where
  pc : s.rip = c.base + 348#64
  roots : Roots l v (byteView s.mem)
  values : VectorAt l v .extended (byteView s.mem) (permuted v ys.toArray)

theorem End.ptr (h : End c l v u ys s) : s.regs.get .r13 + 262144#64 = (area l v .extended).base := by
  rw [h.1.toHeld.bindings.work,Arena.base]
  rfl

theorem End.loaded (h : End c l v u ys s) (k : Second c s) :
    VectorAt l v .extended (byteView (launch c .reverse s).mem) (Pipeline.filled v ys.toArray) := by
  have frame : Impact l v (stack u) .roots (byteView s.mem) (byteView (launch c .reverse s).mem) := by
    constructor
    intro q _ link _
    exact k.ready.link h.1.toHeld q link
  exact frame.vector (a := .extended) (x := Pipeline.filled v ys.toArray) h.1.table.room (by decide) rfl h.filled

theorem End.extension (h : End c l v u ys s) {k : Second c s}
    (r : Reversal k xs tr t) : Extended c l v u ys t := by
  have frame := r.frame h.1.toHeld h.ptr
  refine ⟨h.1.toParsed.advance r.back.2 frame (by decide),r.back.1,
    frame.roots h.1.table.room (by decide) h.1.roots,?_⟩
  have arg : (Transform.launch c .reverse s).regs.get .rdi = s.regs.get .r13 + 262144#64 := k.ready.fields.2.1
  have result := r.body.entries
  rw [k.machine,arg,h.ptr] at result
  have eq : Crypto.Kzg.Fft.Reversed (area l v .extended) (byteView (Transform.launch c .reverse s).mem) (byteView t.mem) 13 := result
  exact Arena.reversed (l := l) (v := v) (cells := ys.toArray) eq (h.loaded k)

#print axioms End.ptr
#print axioms End.loaded
#print axioms End.extension
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
