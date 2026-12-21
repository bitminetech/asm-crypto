import Proofs.KzgRecoverCellsAndKzgProofs.X86RowState

set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open X86
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_valid)
open Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots (other)

variable {l : Layout} {v : Input} {u s t : Cpu} {i : Nat}

theorem location (fit : (stack u).fits) (offset : Address) (lim : offset.toNat ≤ 8) :
    (⟨(stack u).body + offset,8⟩ : Region).Valid ∧
    Within (⟨(stack u).body + offset,8⟩ : Region) (stack u).localFrame := by
  let k := stack u
  have room : k.fits := fit
  have valid : k.localFrame.Valid :=
    stackRegion_valid _ _ (by unfold Stack.fits Stack.size at room; omega)
  have bound : offset.toNat + 8 ≤ k.localFrame.bytes := by change _ ≤ 88; omega
  have eq : regionSlice k.localFrame offset.toNat 8 = ⟨k.body + offset,8⟩ := by
    simp [Stack.body,Stack.localFrame,Crypto.HMACSHA256.stackRegion,regionSlice]
  have a := regionSlice_valid _ _ _ valid bound
  have b := regionSlice_inside _ _ _ valid bound
  rw [eq] at a b
  exact ⟨a,b⟩

theorem Held.write (h : Held l v u s) (regs : t.regs = s.regs) (live : t.ms = none)
    (mem : t.mem = s.mem.writeSize .q (addr s) (BitVec.ofNat 64 i)) :
    Row l v u i t ∧ Layout.StackOnly (stack u) (byteView s.mem) (byteView t.mem) := by
  have loc := location h.table.room.space.room 8#64 (by decide)
  have kept : Layout.StackOnly (stack u) (byteView s.mem) (byteView t.mem) := by
    rw [mem,byteView_write64,addr,h.bindings.sp]
    exact fun q off => Crypto.BlsPairingCheck.outside_store _ _ loc.1 q
      (fun hit => off (Stack.local_in h.table.room.space.room q (loc.2 q hit)))
  refine ⟨⟨⟨h.table.stack kept,?_,?_,live⟩,?_⟩,kept⟩
  · unfold bank
    rw [regs]; exact h.regs
  · erw [count,regs,mem,addr,byteView_read64,byteView_write64,
      other _ _ 8#64 0#64 _ (by decide +kernel),← byteView_read64]
    exact h.size
  · rw [index,addr,mem,addr,regs,byteView_read64,byteView_write64,VerifyBlobKzgProofBatch.StackSlots.same]

theorem Row.localWords (h : Row l v u i s)
    (regs : bank t = bank s)
    (kept : Unchanged (byteView s.mem) (byteView t.mem) (stack u).localFrame) :
    count t = count s ∧ index t = index s := by
  have top : t.regs.get .rsp = s.regs.get .rsp := congrArg Registers.top regs
  have eq (a : Address) (lim : a.toNat ≤ 8) :=
    let loc := location h.table.room.space.room a lim
    Crypto.BlsPairingCheck.keep_word (a := (stack u).body + a)
      (fun q hit => kept q (loc.2 q hit)) loc.1
  simp only [count,index,addr,top,h.bindings.sp,byteView_read64]
  exact ⟨eq 0#64 (by decide),eq 8#64 (by decide)⟩

#print axioms location
#print axioms Held.write
#print axioms Row.localWords
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
