import Proofs.KzgVerifyCellKzgProofBatch.X86SumRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)

theorem Visit.linkFrame (h : Visit c l v p y u i s) (q : Address)
    (away : ¬(stack u).returnSlot.Contains q) :
    (byteView (launch c s).mem).cells q = (byteView (args (located s)).mem).cells q := by
  have link : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact regionSlice_valid _ _ _ (Stack.valid h.fetch.bank.room.space.room)
      (by change 3688 + 8 ≤ 3944;decide)
  have mem : (launch c s).mem = (args (located s)).mem.writeSize .q
      (stack u).child (CellRoutine.link 5 call c.base) := by
    change _ = (args (located s)).mem.writeSize .q ((stack u).body - 8#64) _
    rw [← h.fields.2.2.2.1]
    unfold launch
    rfl
  rw [mem,Crypto.X86_64.byteView_write64]
  exact Crypto.BlsPairingCheck.outside_store _ _ link q away

theorem Site.pointer (h : Site c l v p y u i s) :
    (result c s).mem.readSize .q ((result c s).regs.get .rsp + 120#64) =
      (Totals.cell l v h.visit.index).base := by
  have room := h.visit.fetch.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : 120 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have sep := regionSlices_disjoint _ 120 8 128 32 valid (by decide) (by change _ ≤ 248; decide)
  have same : Unchanged (byteView (args (located s)).mem) (byteView (result c s).mem) (Sum.saved u) := by
    intro q hit
    exact (h.effect.2.stable q (fun bad => sep q ⟨hit,bad⟩)).trans
      (h.visit.linkFrame q (fun bad => Stack.link_local room q
        ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩))
  rw [h.returned.2,byteView_read64]
  refine (keep_word same (regionSlice_valid _ _ _ valid fit)).trans ?_
  rw [h.visit.ready.2.1,Crypto.X86_64.byteView_write64]
  exact VerifyBlobKzgProofBatch.StackSlots.same _ _ _

#print axioms Visit.linkFrame
#print axioms Site.pointer

theorem Site.word (h : Site c l v p y u i s) (off : Nat) (small : off ≤ 112) :
    (byteView (result c s).mem).read64 ((stack u).body + BitVec.ofNat 64 off) =
    (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 off) := by
  have room := h.visit.fetch.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : off + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; omega
  have sep := regionSlices_disjoint _ off 8 128 32 valid (by omega) (by change _ ≤ 248; decide)
  have same : Unchanged (byteView s.mem) (byteView (result c s).mem) (regionSlice (stack u).localFrame off 8) := by
    intro q hit
    refine (h.effect.2.stable q (fun bad => sep q ⟨hit,bad⟩)).trans ?_
    exact h.visit.launched q (fun bad => Stack.link_local room q
      ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩)
      (fun bad => regionSlices_disjoint _ off 8 120 8 valid (by omega)
        (by change _ ≤ 248; decide) q ⟨hit,bad⟩)
  exact keep_word same (regionSlice_valid _ _ _ valid fit)

theorem Site.bank (h : Site c l v p y u i s) : Clear.Bank l v p u (result c s) :=
  h.visit.fetch.bank.move h.saved (fun off small => h.word off (by omega))

theorem Site.outside (h : Site c l v p y u i s) (q : Address)
    (free : ¬(stack u).full.Contains q) :
    (byteView (result c s).mem).cells q = (byteView s.mem).cells q := by
  refine (h.effect.2.stable q (fun bad => free (h.visit.space.2.1 q bad))).trans ?_
  have room := h.visit.fetch.bank.room.space.room
  exact h.visit.launched q (fun bad => free (Stack.link_in room q bad))
    (fun bad => free (Stack.local_in room q (regionSlice_inside _ _ _ (Stack.local_valid room)
      (by change 120 + 8 ≤ 248; decide) q bad)))

theorem Site.index (h : Site c l v p y u i s) : Rows.index (result c s) = BitVec.ofNat 64 i := by
  rw [← h.visit.fetch.idx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [Rows.index,Rows.index,Rows.addr,Rows.addr,h.returned.2,h.visit.fetch.bank.sp,
    byteView_read64,byteView_read64]
  exact h.word 104 (by decide)

#print axioms Site.index

#print axioms Site.word
#print axioms Site.bank
#print axioms Site.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
