import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateMulFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
structure Term (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1435#64
  bank : Clear.Bank l v p u s
  pointer : (byteView s.mem).read64 ((stack u).body + 192#64) = (CellRow.make l v i).poly.base
  idx : (Rows.index s).toNat = i
  number : s.mem.readSize .q (s.regs.get .rsp + 96#64) = BitVec.ofNat 64 j
  live : s.ms = none
  lt : j < 64
  data : Accumulator.Work l v y es i j sum coeff (byteView s.mem)
  value : residue (byteView s.mem) (temp l v u).base =
    encodeValue ((coeff[j]'(lt.trans_eq data.row.len.symm)) * data.row.power)

variable (h : MulSite c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] mulBase multiplied

theorem MulSite.word (a : Nat) (small : a ≤ 112 ∨ a = 192) :
    (byteView (multiplied c s).mem).read64 ((stack u).body + BitVec.ofNat 64 a) =
    (byteView s.mem).read64 ((stack u).body + BitVec.ofNat 64 a) := by
  rw [h.localWord a (by omega) (by omega)]
  have room := h.factor.tick.bank.room.space.room
  have valid := Stack.local_valid room
  have fit : a + 8 ≤ (stack u).localFrame.bytes := by change _ ≤ 248; omega
  have same : Unchanged (byteView s.mem) (byteView (mulEntry c s).mem)
      (regionSlice (stack u).localFrame a 8) :=
    fun q hit => h.factor.altered q (fun bad =>
      Stack.link_local room q ⟨bad,regionSlice_inside _ _ _ valid fit q hit⟩)
  exact keep_word same (regionSlice_valid _ _ _ valid fit)

theorem MulSite.result {log : Events} (ran : VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log) :
    Term c l v p y es u i j sum coeff (multiplied c s) := by
  have tick := h.factor.tick
  have keep := h.saved ran
  have bank := tick.bank.move keep (fun a small => h.word a (by omega))
  refine ⟨(h.returned ran).1,bank,(h.word 192 (by decide)).trans tick.pointer,
    ?_,?_,keep.2.2.2.2.2.2.2.trans tick.live,h.factor.lt,h.data,h.written.1⟩
  · have eq : Rows.index (multiplied c s) = Rows.index s := by
      rw [Rows.index,Rows.index,Rows.addr,Rows.addr,bank.sp,tick.bank.sp,byteView_read64,byteView_read64]
      exact h.word 104 (by decide)
    rw [eq,tick.idx]
  · refine Eq.trans ?_ tick.number
    rw [bank.sp,tick.bank.sp,byteView_read64,byteView_read64]
    exact h.word 96 (by decide)

#print axioms MulSite.word
#print axioms MulSite.result
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
