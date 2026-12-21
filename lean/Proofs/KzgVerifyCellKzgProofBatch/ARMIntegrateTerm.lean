import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateMulFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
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

open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
structure Term (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  pc : s.pc = c.base + 1196#64
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.readReg64 .x27 = BitVec.ofNat 64 i ∧ s.readReg64 .x28 = (Accumulator.area l v).base
  number : s.mem.read64 (s.sp + 96#64) = BitVec.ofNat 64 j
  live : s.status = .Running
  lt : j < 64
  data : Accumulator.Work l v y es i j sum coeff s.mem
  value : residue s.mem (temp l v u).base =
    encodeValue ((coeff[j]'(lt.trans_eq data.row.len.symm)) * data.row.power)

variable (h : MulSite c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] mulBase multiplied

theorem MulSite.word (a : Nat) (small : a ≤ 88 ∨ a = 104) :
    (multiplied c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    s.mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  rw [h.localWord a (by omega)]
  rw [h.factor.altered]
  exact Accumulator.write_keeps h.factor.tick.bank.room _ _ (a := 96)
    (by change _ ≤ 240;decide) (by change _ ≤ 240;omega) (by omega)

theorem MulSite.result {log : Events} (ran : VerifyBlobKzgProofBatch.ARM64.Multiply.Run h.child log) :
    Term c l v p y es u i j sum coeff (multiplied c s) := by
  have tick := h.factor.tick
  obtain ⟨keep,idx,buf⟩ := h.saved ran
  have bank := tick.bank.move keep (fun a small => h.word a (by omega))
  refine ⟨(h.returned ran).1,bank,(h.word 104 (by decide)).trans tick.pointer,
    ⟨idx,buf⟩,?_,keep.2.2.2.2.2.2.2.2.2.trans tick.live,h.factor.lt,h.data,h.written.1⟩
  rw [bank.sp]
  change (multiplied c s).mem.read64 ((stack u).body + BitVec.ofNat 64 96) = _
  rw [h.localWord 96 (by decide),h.factor.altered]
  exact VerifyBlobKzgProofBatch.StackSlots.same _ _ _

#print axioms MulSite.word
#print axioms MulSite.result
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
