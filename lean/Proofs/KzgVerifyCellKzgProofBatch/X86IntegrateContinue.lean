import Proofs.KzgVerifyCellKzgProofBatch.X86IntegratePosted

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

structure Continue (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  pc : s.rip = c.base + (if j < 64 then 1391#64 else 1534#64)
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : (byteView s.mem).read64 ((stack u).body + 192#64) = (CellRow.make l v i).poly.base
  idx : (Rows.index s).toNat = i
  number : s.mem.readSize .q (s.regs.get .rsp + 96#64) = BitVec.ofNat 64 j
  live : s.ms = none
  data : Accumulator.Work l v y es i j sum coeff (byteView s.mem)

structure NextRights (c : Context) (s : Cpu) : Prop where
  grant : Grants c .next s
  target : canonical (s.rip + (-119#64)) = true

attribute [local irreducible] advance

theorem Continue.tick (h : Continue c l v p y es u i j sum coeff s) (lt : j < 64) :
    Tick c l v p y es u i j sum coeff s :=
  ⟨by rw [h.pc,if_pos lt],h.image,h.bank,h.pointer,h.idx,h.number,h.live,h.data⟩

theorem Continue.start (h : Tick c l v p y es u i 0 sum coeff s) :
    Continue c l v p y es u i 0 sum coeff s :=
  ⟨h.pc,h.image,h.bank,h.pointer,h.idx,h.number,h.live,h.data⟩

variable (h : Posted c l v p y es u i j sum coeff s)
include h

theorem Posted.path (r : NextRights c s) :
    Path c s (Native.eventsFor (code .next) s) (advance s) := by
  unfold advance
  exact replay .next s h.pc h.image r.grant

theorem Posted.same_trace (z : Posted c l v p y es w i j sum coeff t)
    (same : stack u = stack w) :
    Native.eventsFor (code .next) s = Native.eventsFor (code .next) t :=
  advance_trace s t h.live z.live (h.pc.trans z.pc.symm)
    (h.bank.sp.trans ((congrArg Stack.body same).trans z.bank.sp.symm))

theorem Posted.resume (r : NextRights c s) :
    Continue c l v p y es u i (j+1) sum coeff (advance s) := by
  have path := h.path r
  obtain ⟨keep,mem,num,pos⟩ := advance_effect s h.live r.target
  have inc : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j+1) := by rw [BitVec.ofNat_add];rfl
  have small : j+1 < 2^64 := Nat.lt_of_le_of_lt h.data.inner.bound (by decide)
  have bound : (BitVec.ofNat 64 (j+1)).toNat = j+1 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [h.number,inc] at num pos
  rw [h.pc,bound] at pos
  have addr : (advance s).rip = c.base +
      (if j+1 < 64 then 1391#64 else 1534#64) := by
    rw [pos,BitVec.add_assoc]
    split <;> rfl
  have room := h.bank.room
  rw [h.number,inc,h.bank.sp] at mem
  have fit : 96 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have word (d : Nat) (sep : d ≤ 88 ∨ 104 ≤ d) (small : d ≤ 192) :
      (byteView (advance s).mem).read64 ((stack u).body + BitVec.ofNat 64 d) =
      (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 d) := by
    rw [mem,Crypto.X86_64.byteView_write64]
    exact Accumulator.write_keeps room _ _ fit (by change _ ≤ 248; omega) (by omega)
  have bank := h.bank.move keep (fun d hd => word d (by omega) (by omega))
  refine ⟨addr,path.keeps_code c.text h.image,bank,(word 192 (by decide) (by decide)).trans h.pointer,
    ?_,num,keep.2.2.2.2.2.2.2.trans h.live,h.data.keep room ?_⟩
  · have eq : Rows.index (advance s) = Rows.index s := by
      rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,h.bank.sp,byteView_read64,byteView_read64]
      exact word 104 (by decide) (by decide)
    rw [eq,h.idx]
  · rw [mem,Crypto.X86_64.byteView_write64]
    exact (room.space.unpublished (Accumulator.write_frame room _ _ fit)).2.1

#print axioms Continue.tick
#print axioms Continue.start
#print axioms Posted.path
#print axioms Posted.same_trace
#print axioms Posted.resume
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
