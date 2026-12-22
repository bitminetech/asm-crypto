import Proofs.Secp256k1Verify.X86Saved

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)
open Crypto.X86_64 (byteView_read64)

private theorem lowLoad (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    X86.step ⟨.mov .q (.reg dst) (.mem (fromReg .rdx off)),len⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get .rdx + off))).setRip (s.rip + BitVec.ofNat 64 len) := by
  rw [step_mov_reg_mem .q dst _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, fromReg]

theorem half_effect (s : Cpu) (live : s.ms = none) :
    let t := runOps (loadHalf ++ compareHalf) s
    GateResult s t (s.rip + 34#64) ∧
    t.flags.cf = (subLimbs (readLimbs (byteView s.mem) (s.rip + 6305#64)) (limbs s)).2 := by
  let u := {s with regs := s.regs.set .rdx (s.rip + 6305#64),rip := s.rip + 7#64}
  have address : runOps loadHalf s = u := by
    simp only [loadHalf,runOps,List.foldl_cons,List.foldl_nil]
    simp [X86.step,Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Value.writeView,Ea.offset,u,BitVec.add_assoc]
  rw [execute_append,address]
  simp only [compareHalf,halfWord,loadWord,runOps,List.foldl_append,
    List.foldl_cons,List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  rw [lowLoad _ _ 0 _ (show u.ms = none from live),step_sub_operand,
    lowLoad _ .rax 8,step_sbb_operand _ .rax (.reg .r9),
    lowLoad _ .rax 16,step_sbb_operand _ .rax (.reg .r10),
    lowLoad _ .rax 24,step_sbb_operand _ .rax (.reg .r11)]
  all_goals try rfl
  all_goals try exact live
  simp (config := {decide := true}) [u,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setReg,Cpu.setRip,
    Regs.get_set_same,Regs.get_set_ne,sub_borrow,sbb_borrow,live,BitVec.add_assoc]
  refine ⟨⟨?_,?_,rfl,rfl⟩,?_⟩
  case' refine_1 => constructor
  all_goals simp (config := {decide := true}) [limbs,readLimbs,subLimbs,byteView_read64,
    Regs.get_set_ne,BitVec.add_assoc]

end Crypto.Secp256k1.Verify.X86_64
