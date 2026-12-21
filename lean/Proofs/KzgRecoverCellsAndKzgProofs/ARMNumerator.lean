import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointPlan

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Numerator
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)

open Spectral (Plain Pass)
open Short (firstBuffer workBuffer coeffBlock)
open Arena (VectorAt)

structure Shift (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (s : State) : Prop extends Spectral.Data .shift l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (Spectral.offset .shift)
  coeff : VectorAt l v .coefficients s.mem (coeffBlock v)
  source : s.readReg64 .x27 = firstBuffer l v
  dest : s.readReg64 .x28 = workBuffer l v

theorem evaluated (h : PointLoop.Head .times c l v u ys 8192 s)
    {a : Plain .numerator c s} (run : Pass a xs log t) : Shift c l v u ys t := by
  have d : Spectral.Data .numerator l v u ys s := h.next
  have core := run.core d
  have values := run.values d
  have saved := (run.frame d).vector h.data.table.room
    (by intro e;cases e) rfl (h.buffers.saved rfl)
  obtain ⟨_,_,_,_,work,_,_,_,ext,src,dst,_⟩ := run.back.2
  exact ⟨⟨core,ext.trans d.vals,(congrArg (· + 524288#64) work).trans d.roots,values⟩,
    run.back.1,saved,src.trans h.ptr.side,dst.trans h.ptr.values⟩

#print axioms evaluated
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Numerator
