import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegratePosted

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

structure Continue (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  pc : s.pc = c.base + (if j < 64 then 1168#64 else 1252#64)
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.readReg64 .x27 = BitVec.ofNat 64 i ∧ s.readReg64 .x28 = (Accumulator.area l v).base
  number : s.readReg64 .x13 = BitVec.ofNat 64 j
  live : s.status = .Running
  data : Accumulator.Work l v y es i j sum coeff s.mem

structure NextRights (c : Context) (s : State) : Prop where
  grant : Grants c .next s

attribute [local irreducible] advance

theorem Continue.tick (h : Continue c l v p y es u i j sum coeff s) (lt : j < 64) :
    Tick c l v p y es u i j sum coeff s :=
  ⟨by rw [h.pc,if_pos lt],h.image,h.bank,h.pointer,h.counters,h.number,h.live,h.data⟩

theorem Continue.start (h : Tick c l v p y es u i 0 sum coeff s) :
    Continue c l v p y es u i 0 sum coeff s :=
  ⟨h.pc,h.image,h.bank,h.pointer,h.counters,h.number,h.live,h.data⟩

variable (h : Posted c l v p y es u i j sum coeff s)
include h

theorem Posted.path (r : NextRights c s) :
    Path c s (decodedEvents (code .next) s) (advance s) := by
  unfold advance
  exact replay .next s h.pc h.image r.grant

theorem Posted.same_trace (z : Posted c l v p y es w i j sum coeff t)
    (same : stack u = stack w) :
    decodedEvents (code .next) s = decodedEvents (code .next) t :=
  advance_trace s t (h.pc.trans z.pc.symm)
    (h.bank.sp.trans ((congrArg Stack.body same).trans z.bank.sp.symm)) (h.number.trans z.number.symm)

theorem Posted.resume (r : NextRights c s) :
    Continue c l v p y es u i (j+1) sum coeff (advance s) := by
  have path := h.path r
  obtain ⟨keep,mem,idx,buf,num,pos⟩ := advance_effect s
  have inc : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j+1) := by rw [BitVec.ofNat_add];rfl
  have small : j+1 < 2^64 := Nat.lt_of_le_of_lt h.data.inner.bound (by decide)
  have bound : (BitVec.ofNat 64 (j+1)).toNat = j+1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [h.number,inc] at num pos
  rw [h.pc,bound] at pos
  have addr : (advance s).pc = c.base +
      (if j+1 < 64 then 1168#64 else 1252#64) := by
    rw [pos,BitVec.add_assoc]
    split <;> rfl
  have bank := h.bank.move keep (fun _ _ => by rw [mem])
  refine ⟨addr,Blocks.keep path h.image,bank,?_,⟨idx.trans h.counters.1,buf.trans h.counters.2⟩,
    num,keep.2.2.2.2.2.2.2.2.2.trans h.live,?_⟩
  · rw [mem,h.pointer]
  · rw [mem]; exact h.data

#print axioms Continue.tick
#print axioms Continue.start
#print axioms Posted.path
#print axioms Posted.same_trace
#print axioms Posted.resume
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
