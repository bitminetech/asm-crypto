import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterLoad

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

theorem Cursor.copied (h : Cursor c l v u ys i s) (lt : i < v.indices.length)
    (copy : Move.Result .cell c (start l v i) (stop l v (indexValue v.indices[i])) 2048 s tr t) :
    Stage c l v u ys (i+1) t ∧ (t.regs.get .rdx).toNat = i ∧ At c .back t := by
  have room := h.table.room
  have ok := Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter.index room.ready lt
  have write : Write l v i (indexValue v.indices[i]) (byteView s.mem) (byteView t.mem) := by
    exact copy.data
  have frame := Write.frame write room lt ok
  have keep := copy.keep
  refine ⟨⟨h.toParsed.advance keep frame (by decide),?_,?_,
      frame.roots room (by decide) h.roots,?_⟩,?_,copy.pc⟩
  · exact copy.path.keeps_code c.text h.image
  · exact copy.forward
  · exact Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter.step room lt h.count h.data h.values write
  · have e : t.regs.get .rdx = s.regs.get .rdx := copy.index
    rw [e,h.index]

#print axioms Cursor.copied
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scatter
