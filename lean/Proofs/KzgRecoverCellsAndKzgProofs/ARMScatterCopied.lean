import Proofs.KzgRecoverCellsAndKzgProofs.ARMScatterLoad

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter (target targetBase index fits Write)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : State} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

theorem Cursor.copied (h : Cursor c l v u ys i s) (lt : i < v.indices.length)
    (copy : Move.Result .cell c (start l v i) (stop l v (indexValue v.indices[i])) 128 s tr t) :
    Stage c l v u ys (i+1) t ∧ (t.readReg64 .x26).toNat = i ∧ At c .back t := by
  have room := h.table.room
  have ok := Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter.index room.ready lt
  have write : Write l v i (indexValue v.indices[i]) s.mem t.mem := by
    rw [copy.data]
    exact Transfer.moved (n := 256) (fits room lt ok) s.mem
  have frame := Write.frame write room lt ok
  have keep := copy.keep
  refine ⟨⟨h.toParsed.advance keep frame (by decide),?_,?_,?_,
      frame.roots room (by decide) h.roots,?_⟩,?_,copy.pc⟩
  · rw [copy.data]
    exact h.mapped.copy _ _ _
  · exact Blocks.keep copy.path h.image
  · exact copy.index.2.trans h.base
  · exact Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter.step room lt h.count h.data h.values write
  · have e : t.readReg64 .x26 = s.readReg64 .x26 := by
      obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := keep
      exact eq
    rw [e,h.index]

#print axioms Cursor.copied
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Scatter
