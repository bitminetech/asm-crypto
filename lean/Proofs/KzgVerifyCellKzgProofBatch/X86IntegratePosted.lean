import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateNext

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

structure Posted (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1510#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : (byteView s.mem).read64 ((stack u).body + 192#64) = (CellRow.make l v i).poly.base
  idx : (Rows.index s).toNat = i
  number : s.mem.readSize .q (s.regs.get .rsp + 96#64) = BitVec.ofNat 64 j
  live : s.ms = none
  data : Accumulator.Work l v y es i (j+1) sum coeff (byteView s.mem)

attribute [local irreducible] added total addEntry placed
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

theorem AddSite.posted_word (_r : StoreAccess c (added c s)) (a : Nat)
    (small : a ≤ 112 ∨ a = 192) :
    (byteView (placed (added c s)).mem).read64 ((stack u).body + BitVec.ofNat 64 a) =
    (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have room := h.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : a + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248;omega
  have eq : Unchanged (byteView (added c s).mem) (byteView (placed (added c s)).mem)
      (Crypto.HMACSHA256.regionSlice (stack u).localFrame a 8) :=
    fun q hit => h.keeps_stack q (Stack.local_in room q (Crypto.HMACSHA256.regionSlice_inside _ _ _ valid fit q hit))
  exact (Crypto.BlsPairingCheck.keep_word eq (Crypto.HMACSHA256.regionSlice_valid _ _ _ valid fit)).trans
    (h.word a small)

theorem AddSite.posted (r : StoreAccess c (added c s)) :
    Posted c l v p y es u i j sum coeff (placed (added c s)) := by
  have bank := h.afterBank
  have reg := h.copy_regs
  have before := h.visit.term
  refine ⟨reg.2,(h.copy_path r).2,bank,
    (h.posted_word r 192 (by decide)).trans before.pointer,
    ?_,?_,reg.1.2.2.2.2.2.2.2.trans h.effect.1.live,h.advanced⟩
  · have eq : Rows.index (placed (added c s)) = Rows.index s := by
      rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,before.bank.sp,byteView_read64,byteView_read64]
      exact h.posted_word r 104 (by decide)
    rw [eq,before.idx]
  · refine Eq.trans ?_ before.number
    rw [bank.sp,before.bank.sp,byteView_read64,byteView_read64]
    exact h.posted_word r 96 (by decide)

#print axioms AddSite.posted_word
#print axioms AddSite.posted
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
