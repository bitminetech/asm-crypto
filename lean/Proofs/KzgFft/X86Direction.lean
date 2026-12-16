import Proofs.KzgFft.X86Indices

namespace Crypto.Kzg.Fft.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

def adjust (inv : Bool) := direction ++ if inv then invertIndex else []

def Adjusted (s t : Cpu) (root : BitVec 64) :=
  t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + 18#64 ∧
  t.regs.get .rax = root ∧
  t.regs.get .rsp = s.regs.get .rsp ∧
  t.regs.get .rbx = s.regs.get .rbx ∧
  t.regs.get .rbp = s.regs.get .rbp ∧
  t.regs.get .r12 = s.regs.get .r12 ∧
  t.regs.get .r13 = s.regs.get .r13 ∧
  t.regs.get .r14 = s.regs.get .r14 ∧
  t.regs.get .r15 = s.regs.get .r15

theorem adjust_effect (s : Cpu) (inv : Bool)
    (live : s.ms = none) (valid : canonical (s.rip + 18#64) = true)
    (flag : s.regs.get .r13 = if inv then 1#64 else 0#64) :
    Adjusted s (execute (adjust inv) s)
      (if inv then (s.regs.get .rbp - s.regs.get .rax) &&& (s.regs.get .rbp - 1#64) else s.regs.get .rax) := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  cases inv <;> simp only [adjust,direction_bytes,directionOps,invertIndex_bytes,invertIndexOps,
    Bool.false_eq_true,if_false,if_true,List.cons_append,List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  all_goals
    rw [step_test_reg_reg _ _ _ live,step_jcc _ _ (by exact live) (fun _ => by
        change canonical (s.rip + 3#64 + 2#64 + 13#64) = true
        simpa only [BitVec.add_assoc] using valid)]
  case' true =>
    rw [step_mov_reg_reg _ _ _ (by exact live),step_sub_reg_reg _ _ _ (by exact live),
      step_lea _ _ _ (by exact live) rfl,step_and_reg_reg _ _ _ (by exact live)]
  all_goals
    simp (config := {decide := true}) [Adjusted,live,flag,Cpu.getReg,Cc.eval,Flags.logic,
      Flags.fromResult,Flags.subResult,Value.trunc,Value.writeView,Size.mask,full,
      Ea.addr,Ea.offset,BitVec.add_assoc,BitVec.and_comm,BitVec.sub_eq_add_neg]

theorem adjust_correct (s : Cpu) (inv : Bool) (k i : Nat) (hk : k < 64) (hi : i < 2^k)
    (live : s.ms = none) (valid : canonical (s.rip + 18#64) = true)
    (flag : s.regs.get .r13 = if inv then 1#64 else 0#64)
    (size : s.regs.get .rbp = BitVec.ofNat 64 (2^k)) (atRoot : s.regs.get .rax = BitVec.ofNat 64 i) :
    Adjusted s (execute (adjust inv) s) (BitVec.ofNat 64 (rootIndex (2^k) i inv)) := by
  have h := adjust_effect s inv live valid flag
  rw [size,atRoot,inverse_word hk hi] at h
  cases inv <;> exact h

#print axioms adjust_correct
end Crypto.Kzg.Fft.X86_64
