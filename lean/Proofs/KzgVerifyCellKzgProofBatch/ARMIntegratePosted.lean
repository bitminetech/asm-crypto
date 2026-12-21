import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateNext

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

structure Posted (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  pc : s.pc = c.base + 1240#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.readReg64 .x27 = BitVec.ofNat 64 i ∧ s.readReg64 .x28 = (Accumulator.area l v).base
  number : s.readReg64 .x13 = BitVec.ofNat 64 j
  live : s.status = .Running
  data : Accumulator.Work l v y es i (j+1) sum coeff s.mem

attribute [local irreducible] added total addEntry placed
variable (h : AddSite c l v p y es u i j sum coeff s)
include h

theorem AddSite.posted_word (r : StoreAccess c (added c s)) (a : Nat)
    (small : a ≤ 104) :
    (placed (added c s)).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    s.mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  have room := h.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : a + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 240;omega
  have eq : Unchanged (added c s).mem (placed (added c s)).mem
      (Crypto.HMACSHA256.regionSlice (stack u).localFrame a 8) :=
    fun q hit => h.keeps_stack r.write q (Stack.local_in room q (Crypto.HMACSHA256.regionSlice_inside _ _ _ valid fit q hit))
  exact (Crypto.BlsPairingCheck.keep_word eq (Crypto.HMACSHA256.regionSlice_valid _ _ _ valid fit)).trans
    (h.word a small)

theorem AddSite.posted (r : StoreAccess c (added c s)) :
    Posted c l v p y es u i j sum coeff (placed (added c s)) := by
  have bank := h.afterBank r.write
  have reg := h.copy_regs r.write
  have before := h.visit.term
  refine ⟨reg.2.1,(h.copy_path r).2,bank,
    (h.posted_word r 104 (by decide)).trans before.pointer,
    ⟨reg.2.2.1,reg.2.2.2.1⟩,reg.2.2.2.2,reg.1.2.2.2.2.2.2.2.2.2.trans h.effect.1.live,h.advanced r.write⟩


#print axioms AddSite.posted_word
#print axioms AddSite.posted
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
