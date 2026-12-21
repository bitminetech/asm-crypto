import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorRun
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCall

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u w : Cpu} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

structure Bound (l : Layout) (v : Input) (u s : Cpu) (i : Nat) : Prop where
  room : Table.Room l v (stack u)
  sp : s.regs.get .rsp = (stack u).body
  work : s.regs.get .r13 = l.work + 8#64
  root : s.regs.get .r12 = (area l v .factor).base
  index : s.mem.readSize .q (s.regs.get .rsp + 16#64) = BitVec.ofNat 64 i

theorem Bound.same (h : Bound l v u s i) (k : Bound l v w t i)
    (st : (stack u).body = (stack w).body) : Same s t :=
  ⟨h.sp.trans (st.trans k.sp.symm),h.work.trans k.work.symm,
    h.root.trans k.root.symm,h.index.trans k.index.symm⟩

theorem Bound.entry {b : Step} (h : Bound l v u s i) (r : Ready c b s) :
    Launch l v (stack u) (byteView s.mem) (byteView (launch c b s).mem) := by
  refine ⟨h.room,?_⟩
  intro q away
  have valid : (stack u).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (Stack.valid h.room.space.room)
      (by change 2352 + 8 ≤ 2448; decide)
  rw [r.pushed,Crypto.X86_64.byteView_write64,h.sp]
  exact Crypto.BlsPairingCheck.outside_store _ _ valid q away

theorem Bound.digit (h : Bound l v u s i) :
    s.regs.get .r13 + (s.mem.readSize .q (s.regs.get .rsp + 16#64) <<< 5) + 1576960#64 = (Short.digit l v i).base := by
  rw [← Short.address,h.index,h.work,Arena.base]
  change _ = l.work + 8#64 + 1576960#64 + _
  bv_omega

theorem Bound.factor (h : Bound l v u s i) :
    s.regs.get .r13 + 1582080#64 = (area l v .factor).base := by
  rw [h.work,Arena.base];rfl

theorem Bound.tmp (h : Bound l v u s i) :
    s.regs.get .r13 + 1582112#64 = (area l v (temp false)).base := by
  rw [h.work,Short.temp_base];rfl

theorem Bound.first (h : Bound l v u s i) :
    s.regs.get .r13 + 1576960#64 = (Short.digit l v 0).base := by
  rw [← Short.first,h.work,Arena.base];rfl

#print axioms Bound.same
#print axioms Bound.entry
#print axioms Bound.digit
#print axioms Bound.factor
#print axioms Bound.tmp
#print axioms Bound.first
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
