import Proofs.KzgVerifyCellKzgProofBatch.InterpolationWords
import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateInit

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

structure Tick (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1391#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  pointer : (byteView s.mem).read64 ((stack u).body + 192#64) = (CellRow.make l v i).poly.base
  idx : (Rows.index s).toNat = i
  number : s.mem.readSize .q (s.regs.get .rsp + 96#64) = BitVec.ofNat 64 j
  live : s.ms = none
  data : Accumulator.Work l v y es i j sum coeff (byteView s.mem)

attribute [local irreducible] init

theorem Complete.init_path (h : Complete c l v p y es u i s) (image : Installed c s)
    (g : Grants c .init s) :
    Path c s (Native.eventsFor (code .init) s) (init s) := by
  unfold init
  exact replay .init s h.pc image g

theorem Complete.start (h : Complete c l v p y es u i s) (image : Installed c s)
    (g : Grants c .init s) :
    ∃ sum coeff, Tick c l v p y es u i 0 sum coeff (init s) := by
  have path := h.init_path image g
  obtain ⟨a,b,data⟩ := h.data
  obtain ⟨keep,pos,zero,mem⟩ := init_effect s h.live
  have room := h.bank.room
  rw [h.bank.sp] at mem
  have fit : 96 + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; decide
  have word (d : Nat) (sep : d ≤ 88 ∨ 104 ≤ d) (small : d ≤ 192) :
      (byteView (init s).mem).read64 ((stack u).body + BitVec.ofNat 64 d) =
      (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 d) := by
    rw [mem,Crypto.X86_64.byteView_write64]
    exact Accumulator.write_keeps room _ _ fit (by change _ ≤ 248; omega) (by omega)
  have bank := h.bank.move keep (fun d hd => word d (by omega) (by omega))
  refine ⟨a,b,?_,path.keeps_code c.text image,bank,(word 192 (by decide) (by decide)).trans h.pointer,
    ?_,zero,keep.2.2.2.2.2.2.2.trans h.live,data.start.keep room ?_⟩
  · rw [pos,h.pc,BitVec.add_assoc];rfl
  · have eq : Rows.index (init s) = Rows.index s := by
      rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,h.bank.sp,byteView_read64,byteView_read64]
      exact word 104 (by decide) (by decide)
    rw [eq,h.idx]
  · rw [mem,Crypto.X86_64.byteView_write64]
    exact (room.space.unpublished (Accumulator.write_frame room _ _ fit)).2.1

theorem Complete.paired (h : Complete c l v p y es u i s) (z : Complete c l v p y es w i t)
    (same : stack u = stack w) (left : Installed c s) (right : Installed c t)
    (a : Grants c .init s) (b : Grants c .init t) :
    ∃ log : Events, Path c s log (init s) ∧ Path c t log (init t) ∧ log.length = 1 := by
  have eq := init_trace s t (h.pc.trans z.pc.symm)
    (h.bank.sp.trans ((congrArg Stack.body same).trans z.bank.sp.symm))
  exact ⟨_,h.init_path left a,eq.symm ▸ z.init_path right b,rfl⟩

#print axioms Complete.init_path
#print axioms Complete.start
#print axioms Complete.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
