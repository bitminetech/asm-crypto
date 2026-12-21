import Proofs.KzgVerifyCellKzgProofBatch.X86SumArgs

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

structure Visit (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  fetch : Fetch c l v p y u i s
  rights : Grants c .args (located s)
  target : canonical (CellRoutine.target call c.base) = true
  push : PermittedAccesses c.auth (args (located s)) (Calls.call call) (Calls.callPush (args (located s)))

attribute [local irreducible] args located

def Visit.index (h : Visit c l v p y u i s) :=
  p.places[i]'(h.fetch.lt.trans_eq h.fetch.totals.batch.places.symm)

theorem Visit.bound (h : Visit c l v p y u i s) : h.index < p.keys.size :=
  Totals.place p i _

theorem Visit.pointers (h : Visit c l v p y u i s) :
    dest (located s) = (Totals.cell l v h.index).base ∧
    rightArg (located s) = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base := by
  obtain ⟨_,keep,mem,idx,pos⟩ := h.fetch.effect
  have table : (byteView s.mem).read64 ((stack u).body + 48#64) = (Columns.area l v 6).base :=
    h.fetch.bank.columns 6
  have powers : (byteView s.mem).read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.fetch.bank.columns 5
  rw [dest,rightArg,keep.1,h.fetch.bank.sp,mem,byteView_read64,byteView_read64,table,powers,idx,pos]
  constructor
  · change (Columns.area l v 6).base + (BitVec.ofNat 64 h.index <<< 5) =
      (Columns.area l v 6).base + BitVec.ofNat 64 (32 * h.index)
    rw [BitVec.ofNat_mul]
    bv_omega
  · simpa only [Crypto.Kzg.VerifyCellKzgProofBatch.Powers.base] using shifted l v i

theorem Visit.ready (h : Visit c l v p y u i s) :
    let t := args (located s)
    Arrays.Keep s t ∧ t.mem = s.mem.writeSize .q ((stack u).body + 120#64) (Totals.cell l v h.index).base ∧
    t.rip = c.base + 1075#64 ∧
    t.regs.get .rdi = (Totals.cell l v h.index).base ∧
    t.regs.get .rsi = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base ∧
    t.regs.get .rdx = (stack u).body + 128#64 := by
  obtain ⟨pc,keep,mem,idx,_⟩ := h.fetch.effect
  have sp := keep.1.trans h.fetch.bank.sp
  obtain ⟨k,m,after,d,r,q⟩ := args_effect (located s) (h.fetch.effect.2.1.2.2.2.2.2.2.2.trans h.fetch.live)
  refine ⟨keep.trans k,?_,?_,d.trans h.pointers.1,r.trans h.pointers.2,?_⟩
  · rw [m,mem,sp,h.pointers.1]
  · rw [after,pc,BitVec.add_assoc];rfl
  · rw [q,sp]

#print axioms Visit.bound
#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
