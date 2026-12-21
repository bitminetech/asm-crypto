import Proofs.KzgRecoverCellsAndKzgProofs.ARMNumeratorPlan
import Proofs.KzgRecoverCellsAndKzgProofs.ARMCosetPass

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.CosetPhase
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

open Spectral (Twisted Turn)
open Transforms (Step)
open Numerator (Shift)
open Arena (VectorAt)
open Short (coeffBlock workBuffer)
open Duplicate (Core)

abbrev shifted (v : Input) (ys : List CosetEvals) := Transforms.output v ys.toArray .shift

structure Shifted (c : Context) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (s : State) : Prop extends Duplicate.Before .shifted c l v u ys (shifted v ys) s where
  ext : s.readReg64 .x26 = (area l v .extended).base

theorem afterShift (h : Shift c l v u ys s) {a : Twisted .shift c s} (r : Turn a xs log t) :
    Shifted c l v u ys t := by
  have d := h.toData
  have frame := r.frame d
  have coeff := frame.vector h.data.table.room (by intro e;cases e) rfl h.coeff
  have both : Short.Both l v t.mem (shifted v ys) := ⟨coeff,r.values d⟩
  obtain ⟨_,_,_,_,_,_,_,_,ext,src,dst,_⟩ := r.back.2
  exact ⟨⟨r.core d,r.back.1,both,src.trans h.source,fun _ => dst.trans h.dest⟩,ext.trans d.vals⟩

structure Denominator (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (s : State) : Prop extends Spectral.Data .denominator l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (Spectral.offset .denominator)
  numerator : VectorAt l v .extended s.mem (shifted v ys)
  ext : s.readReg64 .x26 = (area l v .extended).base

private theorem preserved (s : State) :
    (Duplicate.setup .shifted s).readReg64 .x26 = s.readReg64 .x26 := by
  simp (config := {decide := true}) [Duplicate.setup,Duplicate.code,runDecoded,execInstWithSvc,
    execLogicalShift,evalLogical,shiftVal,shift64,execMoveWide,Crypto.BlsFp12Conjugate.ARM64.move,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,RegFile.write,RegFile.read]

theorem afterCopy (h : Shifted c l v u ys s)
    (r : Duplicate.Run .shifted c l v s xs log t)
    (g : Duplicate.After .shifted c l v u ys (shifted v ys) t) :
    Denominator c l v u ys t := by
  have ext := r.result.keep.2.2.2.2.2.2.2.2.1.trans ((preserved s).trans h.ext)
  refine ⟨⟨g.toCore,g.dest,?_,g.values⟩,g.pc,g.both.extended,ext⟩
  rw [Spectral.table,g.work,Arena.base];rfl

#print axioms afterShift
#print axioms afterCopy
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.CosetPhase
