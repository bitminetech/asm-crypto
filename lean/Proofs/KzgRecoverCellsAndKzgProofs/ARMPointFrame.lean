import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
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

theorem unchanged (h : Core l v u ys s) (mem : t.mem = s.mem) (regs : Factors.main t = Factors.main s)
    (live : t.status = .Running) : Core l v u ys t :=
  h.update (a := .temporary) regs live (by rw [mem];exact ⟨fun _ _ _ _ => rfl⟩) (by decide)

structure Advanced (p : Stage) (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (s : State) : Prop extends Core l v u ys s where
  ptr : Ptr p l v s
  iter : index s = BitVec.ofNat 64 i
  buffers : Buffers l v ys.toArray p (i+1) s.mem

theorem StateAt.wrote (h : StateAt p l v u ys i s) (hi : i < 8192) (keep : Keep s t)
    (value : residue s.mem (area l v (temp false)).base = encodeValue (Pointwise.term v ys.toArray p i hi))
    (copy : Transfer.Copied (area l v (temp false)).base (Pointwise.target l v i).base 32 s.mem t.mem) :
    Advanced p l v u ys i t := by
  obtain ⟨f,buf⟩ := h.buffers.next h.data.table.room hi value copy
  obtain ⟨core,ptr,idx⟩ := h.preserve keep f (by decide)
  exact ⟨core,ptr,idx,buf⟩

#print axioms unchanged
#print axioms StateAt.wrote
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
