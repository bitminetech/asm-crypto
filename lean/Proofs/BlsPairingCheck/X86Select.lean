import Proofs.BlsPairingCheck.X86Arguments
import Proofs.BlsPairingCheck.X86Call

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop.X86_64 (Carried)

structure Preserved (s t : X86.Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = s.ms

variable {s t : X86.Cpu} {l : Layout} {i n k : Nat} {len : Word}

theorem Preserved.refl (s : X86.Cpu) : Preserved s s := ⟨rfl,rfl⟩

theorem Preserved.trans {u : X86.Cpu} (h : Preserved s t) (g : Preserved t u) : Preserved s u :=
  ⟨g.stack.trans h.stack,
   g.live.trans h.live⟩

private theorem scale (k : Nat) (hk : k < 4) :
    (Value.imulPair .q (BitVec.ofNat 64 k) 576#64).1 = BitVec.ofNat 64 (576 * k) := by
  have z : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases z with rfl|rfl|rfl|rfl <;> decide +kernel

theorem prepare_g2 (h : Pointers l i n k s) (room : k < 4) (live : s.ms = none) :
    let t := execute g2Args s
    Preserved s t ∧ t.rip = s.rip + 25#64 ∧ t.mem = s.mem ∧
    Pointers l i n k t ∧ t.regs.get .rbx = l.row k ∧ G2Args l i k t := by
  dsimp only
  obtain ⟨work,output,remaining,current,count⟩ := h

  simp only [g2Args,execute,List.foldl_cons,List.foldl_nil]
  rw [step_imulr .q .rbx (.reg .r15) (some 576) live (by decide) rfl]
  dsimp only
  rw [step_lea .q .rbx {base := some .rbp,index := some .rbx,disp := 1152} (by exact live) rfl]
  rw [step_lea .q .rdi (fromReg .r14 144) (by exact live) rfl]
  rw [step_lea .q .rsi (fromReg .rbx) (by exact live) rfl]
  refine ⟨⟨?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,?_,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,Ea.offset,
    fromReg,Scale.toVal,Regs.get_set_same,Regs.get_set_ne,
    work,output,remaining,current,count,scale k room,Layout.row,Layout.queue,BlsMillerLoop.addr,BitVec.add_assoc]
  all_goals bv_omega

#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms prepare_g2

end Crypto.BlsPairingCheck.X86_64
