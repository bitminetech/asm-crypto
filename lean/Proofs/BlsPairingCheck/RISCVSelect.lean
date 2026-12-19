import Proofs.BlsPairingCheck.RISCVArguments
import Proofs.BlsPairingCheck.RISCVCall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop.RISCV64 (Carried)

structure Preserved (s t : Crypto.RISCV64.CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {i n k : Nat} {len : Word}

theorem Preserved.refl (s : Crypto.RISCV64.CPU) : Preserved s s := ⟨rfl,rfl,rfl⟩

theorem Preserved.trans {u : Crypto.RISCV64.CPU} (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨g.stack.trans h.stack,
   g.gp.trans h.gp,
   g.tp.trans h.tp⟩

private theorem low_product (s : CPU) :
    (Crypto.AES128CTR.RISCV64.Op.core (.mul false 23 22 5)).step s =
      (s.advance 4).put 23 (BitVec.ofNat 64 ((s.reg 22).toNat * (s.reg 5).toNat)) := rfl

private theorem scale (k : Nat) (hk : k < 4) :
    BitVec.ofNat 64 (k % 18446744073709551616 * 576) = BitVec.ofNat 64 (576 * k) := by
  have z : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases z with rfl|rfl|rfl|rfl <;> decide +kernel

theorem prepare_g2 (h : Pointers l i n k s) (room : k < 4) :
    let t := runDecoded g2Args s
    Preserved s t ∧ t.pc = s.pc + 20#64 ∧ t.mem = s.mem ∧
    Pointers l i n k t ∧ t.reg 23 = l.row k ∧ G2Args l i k t := by
  dsimp only
  obtain ⟨work,output,remaining,current,count⟩ := h
  simp only [g2Args,runDecoded,List.foldl_cons,List.foldl_nil,scalar_step,low_product]
  simp (config := {decide := true}) [CPU.reg] at work output remaining current count
  refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Instruction.step,CPU.advance,CPU.reg,CPU.put,
    work,output,remaining,current,count,scale k room,Layout.row,Layout.queue,BlsMillerLoop.addr,BitVec.add_assoc]
  all_goals rw [BitVec.add_comm,BitVec.add_assoc]

#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms prepare_g2

end Crypto.BlsPairingCheck.RISCV64
