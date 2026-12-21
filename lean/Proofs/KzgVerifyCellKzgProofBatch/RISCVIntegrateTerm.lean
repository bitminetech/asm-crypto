import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateMulFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open Crypto.HMACSHA256 (regionSlice_valid regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsPairingCheck (keep_word)
structure Term (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i j : Nat) (sum coeff : Array Fr) (s : CPU) : Prop where
  pc : s.pc = c.base + 934#64
  bank : Clear.Bank l v p u s
  pointer : s.mem.read64 ((stack u).body + 104#64) = (CellRow.make l v i).poly.base
  counters : s.reg 25 = BitVec.ofNat 64 i ∧ s.reg 26 = (Accumulator.area l v).base
  number : s.reg 27 = BitVec.ofNat 64 j
  lt : j < 64
  data : Accumulator.Work l v y es i j sum coeff s.mem
  value : residue s.mem (temp l v u).base =
    encodeValue ((coeff[j]'(lt.trans_eq data.row.len.symm)) * data.row.power)

variable (h : MulSite c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] mulBase multiplied

theorem MulSite.word (a : Nat) (small : a ≤ 104) :
    (multiplied c s).mem.read64 ((stack u).body + BitVec.ofNat 64 a) =
    s.mem.read64 ((stack u).body + BitVec.ofNat 64 a) := by
  rw [h.localWord a (by omega) (by omega)]
  rw [h.factor.altered]

theorem MulSite.result {log : Events} (ran : VerifyBlobKzgProofBatch.RISCV64.Multiply.Run h.child log) :
    Term c l v p y es u i j sum coeff (multiplied c s) := by
  have tick := h.factor.tick
  obtain ⟨keep,idx,buf,num⟩ := h.saved ran
  have bank := tick.bank.move keep (fun a small => h.word a (by omega))
  refine ⟨(h.returned ran).1,bank,(h.word 104 (by decide)).trans tick.pointer,
    ⟨idx,buf⟩,num,h.factor.lt,h.data,h.written.1⟩


#print axioms MulSite.word
#print axioms MulSite.result
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
