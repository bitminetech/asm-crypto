import Proofs.KzgVerifyCellKzgProofBatch.ARMSumArgs

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

structure Visit (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u : State) (i : Nat) (s : State) : Prop where
  fetch : Fetch c l v p y u i s
  read : Read (located s)

attribute [local irreducible] args located

def Visit.index (h : Visit c l v p y u i s) :=
  p.places[i]'(h.fetch.lt.trans_eq h.fetch.totals.batch.places.symm)

theorem Visit.bound (h : Visit c l v p y u i s) : h.index < p.keys.size :=
  Totals.place p i _

theorem Visit.pointers (h : Visit c l v p y u i s) :
    dest (located s) = (Totals.cell l v h.index).base ∧
    rightArg (located s) = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base := by
  obtain ⟨_,keep,mem,idx,pos⟩ := h.fetch.effect
  have table : s.mem.read64 ((stack u).body + 48#64) = (Columns.area l v 6).base :=
    h.fetch.bank.columns 6
  have powers : s.mem.read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.fetch.bank.columns 5
  rw [dest,rightArg,keep.1,h.fetch.bank.sp,mem,table,powers,idx,pos]
  constructor
  · change (Columns.area l v 6).base + (BitVec.ofNat 64 h.index <<< 5) =
      (Columns.area l v 6).base + BitVec.ofNat 64 (32 * h.index)
    rw [BitVec.ofNat_mul]
    bv_omega
  · simpa only [Crypto.Kzg.VerifyCellKzgProofBatch.Powers.base] using shifted l v i

theorem Visit.ready (h : Visit c l v p y u i s) :
    let t := args (located s)
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = c.base + 908#64 ∧
    t.readReg64 .x0 = (Totals.cell l v h.index).base ∧
    t.readReg64 .x1 = (Crypto.Kzg.VerifyCellKzgProofBatch.Powers.cell l v i).base ∧
    t.readReg64 .x2 = (stack u).body + 112#64 ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Totals.cell l v h.index).base := by
  obtain ⟨pc,keep,mem,idx,_⟩ := h.fetch.effect
  have sp := keep.1.trans h.fetch.bank.sp
  obtain ⟨k,m,after,d,r,q,j,save⟩ := args_effect (located s) h.read
  refine ⟨keep.trans k,m.trans mem,?_,d.trans h.pointers.1,r.trans h.pointers.2,?_,j.trans idx,save.trans h.pointers.1⟩
  · rw [after,pc,BitVec.add_assoc];rfl
  · rw [q,sp]

#print axioms Visit.bound
#print axioms Visit.pointers
#print axioms Visit.ready
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
