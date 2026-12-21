import Proofs.KzgRecoverCellsAndKzgProofs.X86GapStore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Parsed Keep Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Crypto.Reference.KzgCellIndices (indexValue)
open Gap (present Stores address)
open Pipeline (gaps)
open Crypto.Kzg.BatchImages.IndexCheck (data)
open Crypto.KzgCellIndices (indexAddress)
open Crypto.X86_64 (byteView byteView_read64)

variable {c : Context} {l : Layout} {v : Input} {u w s t z : Cpu} {i j : Nat}
  {ys : List CosetEvals} {xs tr : Log}

attribute [local irreducible] move gaps present

theorem Row.destination (h : Row c l v u ys i s) : dest s = address l v (gaps v i).size := by
  have base : s.regs.get .r13 + 1581056#64 = (area l v .missing).base := by
    rw [h.toHeld.bindings.work,Arena.base]
    rfl
  rw [dest,address,← base,← h.length,
    Nat.mul_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  bv_omega

structure Saved (c : Context) (l : Layout) (v : Input) (u : Cpu) (ys : List CosetEvals)
    (i : Nat) (s : Cpu) : Prop extends ListAt c l v u ys (i+1) s where
  ci : (s.regs.get .rdx).toNat = i
  pc : At c .next s

theorem Row.skip (h : Row c l v u ys i s) (pos : At c .next s)
    (yes : present v i 0 = true) : Saved c l v u ys i s := by
  refine ⟨⟨h.toFrame,?_,?_⟩,h.ci,pos⟩
  · rw [Gap.unchanged yes]; exact h.stored
  · rw [Gap.unchanged yes]; exact h.length

theorem Row.write (h : Row c l v u ys i s) (pos : At c .save s)
    (lt : i < 128) (no : present v i 0 = false) (grant : Grants c .save s) :
    Saved c l v u ys i (move .save s) := by
  have path := blockPath .save s pos h.image grant
  obtain ⟨stable,mem,ci,len,pc⟩ := save s h.live
  have eq : s.regs.get .rdx = BitVec.ofNat 64 i := by rw [← h.ci,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [h.destination,eq] at mem
  obtain ⟨frame,stored⟩ := Gap.store h.stored h.table.room lt no
  have limit := Gap.room h.table.room.ready lt no
  have after := h.toFrame.step (t := move .save s) stable (Blocks.keep path h.image)
    (by rw [mem]; exact frame)
  refine ⟨⟨after,by rw [mem]; exact stored,?_⟩,by rw [ci,h.ci],?_⟩
  · rw [len,Gap.append no,Array.size_push,BitVec.toNat_add,h.length,show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  · change s.rip = c.base + 396#64 at pos
    rw [At,pc,pos,BitVec.add_assoc]
    rfl

#print axioms Row.destination
#print axioms Row.skip
#print axioms Row.write
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
