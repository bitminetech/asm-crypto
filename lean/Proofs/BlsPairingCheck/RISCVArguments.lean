import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.RISCVCode
import Proofs.BlsMillerLoop.RISCVCarry
import Proofs.AES128CTR.RISCV64Transpose

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop.RISCV64 (Prepared Carried)

structure Pointers (l : Layout) (i n k : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  work : s.reg 18 = l.work
  output : s.reg 19 = l.valid
  remaining : s.reg 20 = BitVec.ofNat 64 n
  current : s.reg 21 = l.current i
  count : s.reg 22 = BitVec.ofNat 64 k

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {i n k : Nat} {len : Word}

theorem Pointers.carry (h : Pointers l i n k s) (r : Carried s t) :
    Pointers l i n k t :=
  ⟨r.s18.trans h.work,
   r.s19.trans h.output,
   r.s20.trans h.remaining,
   r.s21.trans h.current,
   r.s22.trans h.count⟩

theorem scalar_step (s : CPU) (op : Crypto.RISCV64.Op) (bytes : Nat) :
    (scalar op bytes).step s = (Instruction.mk op bytes).step s := rfl

theorem prepare_g1 (current : s.reg 21 = l.current i) (slot : s.reg 23 = l.row k) :
    let t := runDecoded g1Args s
    BlsMillerLoop.RISCV64.Prepared s t 6#64 ∧ G1Args l i k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [g1Args,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,← current,← slot,BitVec.add_assoc]

theorem prepare_conj (work : s.reg 18 = l.work) :
    let t := runDecoded conjArgs s
    BlsMillerLoop.RISCV64.Prepared s t 8#64 ∧ ConjArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [conjArgs,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

theorem prepare_miller (work : s.reg 18 = l.work) (count : s.reg 22 = BitVec.ofNat 64 k) :
    let t := runDecoded millerArgs s
    BlsMillerLoop.RISCV64.Prepared s t 18#64 ∧ MillerArgs l k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [millerArgs,conjArgs,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Layout.temp,Layout.queue,← work,Layout.pool,← count,BitVec.add_assoc]

theorem prepare_mul (work : s.reg 18 = l.work) :
    let t := runDecoded mulArgs s
    BlsMillerLoop.RISCV64.Prepared s t 10#64 ∧ MulArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [mulArgs,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

#print axioms Pointers.carry
#print axioms scalar_step
#print axioms prepare_g1
#print axioms prepare_conj
#print axioms prepare_miller
#print axioms prepare_mul

end Crypto.BlsPairingCheck.RISCV64
