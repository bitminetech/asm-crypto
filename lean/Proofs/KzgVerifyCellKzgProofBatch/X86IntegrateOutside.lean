import Proofs.KzgVerifyCellKzgProofBatch.X86IntegratePaired

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open VerifyBlobKzgProofBatch.X86_64.Multiply (cost)
attribute [local irreducible] advance placed added multiplied addEntry mulEntry product total


open Crypto.HMACSHA256 (regionSlice_inside)
variable {head mul mid add write tail : Events}

theorem MulSite.outside (h : MulSite c l v p y es u i j sum coeff s) (q : Address)
    (free : ¬(stack u).full.Contains q) (_away : ¬(Accumulator.temporary l v).Contains q) :
    (byteView (multiplied c s).mem).cells q = (byteView s.mem).cells q := by
  have room := h.factor.tick.bank.room
  have fit : 160 + 32 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have depth : 40 ≤ (stack u).depth := by change _ ≤ 3688; decide
  refine (h.frame q (fun bad => free (Stack.local_in room.space.room q
    (regionSlice_inside _ _ _ (Stack.local_valid room.space.room) fit q bad)))
    (fun bad => free (Stack.child_in room.space.room depth q bad))).trans ?_
  exact h.factor.altered q (fun bad => free (Stack.link_in room.space.room q bad))

theorem AddSite.outside (h : AddSite c l v p y es u i j sum coeff s)
    (q : Address)
    (free : ¬(stack u).full.Contains q) (away : ¬(Accumulator.area l v).Contains q) :
    (byteView (placed (added c s)).mem).cells q = (byteView s.mem).cells q := by
  have r := h.bank.room
  have store := Totals.copy_result (byteView (added c s).mem) (Sum.sumSlot u)
    (Accumulator.cell l v j) h.destInfo.1 rfl
  rw [h.memory]
  refine (store.frame q (fun bad => away ((Accumulator.location r h.visit.term.lt).2 q bad))).trans
    ((h.effect.2.stable q (fun bad => free (h.visit.space.2.1 q bad))).trans ?_)
  have fit : 120 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248;decide
  exact h.visit.altered q (fun bad => free (Stack.link_in r.space.room q bad))
    (fun bad => free (Stack.local_in r.space.room q
      (regionSlice_inside _ _ _ (Stack.local_valid r.space.room) fit q bad)))

theorem Turn.outside (h : Turn c l v p y es u i j sum coeff s head mul mid add write tail)
    (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Accumulator.area l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q) :
    (byteView (next c s).mem).cells q = (byteView s.mem).cells q := by
  unfold next writeback
  refine Eq.trans ?_ ((h.last.outside q free away).trans
    (h.first.outside q free temp))
  have post := h.last.posted h.permit.last.store
  have mem := (advance_effect _ post.live h.permit.last.next.target).2.1
  rw [mem,post.bank.sp,Crypto.X86_64.byteView_write64]
  exact post.bank.room.localWrite _ 96#64 _ (by decide) q free

#print axioms MulSite.outside
#print axioms AddSite.outside
#print axioms Turn.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
