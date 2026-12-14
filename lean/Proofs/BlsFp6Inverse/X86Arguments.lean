import Proofs.BlsFp6Inverse.X86Invocation
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp6Inverse.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (step_mov)

structure Pointers (origin current : Cpu) : Prop where
  input : current.regs.get .rbp = (layout origin).inputBase
  output : current.regs.get .rbx = (layout origin).resultBase
  work : current.regs.get .rsp = (layout origin).workBase

def argAddress (s : Cpu) (op : Operand) : Val :=
  s.regs.get (baseRegister op.group) + BitVec.ofNat 64 op.offset

theorem Pointers.address {origin current : Cpu} (p : Pointers origin current) (op : Operand) :
    argAddress current op = op.address (layout origin) := by
  unfold argAddress Operand.address
  cases op.group
  · rw [baseRegister, p.input]; rfl
  · rw [baseRegister, p.work]; rfl
  · rw [baseRegister, p.output]; rfl

def addressState (s : Cpu) (off : Nat) (reg : GPR) (op : Operand) : Cpu :=
  {s with regs := s.regs.set reg (argAddress s op), rip := s.rip + BitVec.ofNat 64 (address off reg op).len}

theorem address_effect (s : Cpu) (off : Nat) (reg : GPR) (op : Operand) (live : s.ms = none) :
    step (address off reg op) s = addressState s off reg op := by
  unfold addressState argAddress
  simp only [address]
  split
  · rename_i direct
    have zero : op.offset = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at direct
      exact direct.2
    simp only [zero]
    change step _ s = {s with regs := s.regs.set reg (s.regs.get (baseRegister op.group) + 0#64), rip := s.rip + 3#64}
    simp only [BitVec.add_zero]
    change step ⟨.mov .q (.reg reg) (.reg (baseRegister op.group)), 3⟩ s = _
    rw [step_mov _ _ _ _ live (by cases reg <;> cases op.group <;> rfl) (by rfl)]
    simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView_q]
  · unfold Crypto.BlsFp6Mul.X86_64.address
    exact lea_reg _ _ _ _ _ live

private theorem preserves_arg (s : Cpu) (off : Nat) (reg : GPR) (a b : Operand)
    (safe : reg = .rdi ∨ reg = .rsi ∨ reg = .rdx) :
    argAddress (addressState s off reg a) b = argAddress s b := by
  rcases safe with rfl | rfl | rfl <;> cases grp : b.group <;>
    simp (config := {decide := true}) [argAddress, addressState, grp, baseRegister, Regs.get_set_ne]

def argumentCodes (off : Nat) (args : List Operand) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] args).map fun (reg, op) => address off reg op

structure Prepared (off : Nat) (args : List Operand) (s t : Cpu) : Prop where
  arg0 : ∀ a, args[0]? = some a → t.regs.get .rdi = argAddress s a
  arg1 : ∀ a, args[1]? = some a → t.regs.get .rsi = argAddress s a
  arg2 : ∀ a, args[2]? = some a → t.regs.get .rdx = argAddress s a
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = s.ms
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (((argumentCodes off args).map Instr.len).sum)

private theorem prepared_binary (off : Nat) (a b : Operand) (s : Cpu) (live : s.ms = none) :
    Prepared off [a,b] s (execute (argumentCodes off [a,b]) s) := by
  change Prepared off [a,b] s (step (address off .rsi b) (step (address off .rdi a) s))
  rw [address_effect s _ _ _ live, address_effect _ _ _ _ (show (addressState s off .rdi a).ms = none from live)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro x eq
    obtain rfl : a = x := Option.some.inj eq
    simp (config := {decide := true}) [addressState, Regs.get_set_ne, Regs.get_set_same]
  · intro x eq
    obtain rfl : b = x := Option.some.inj eq
    rw [show ∀ z : Cpu, (addressState z off .rsi b).regs.get .rsi = argAddress z b from
      fun z => by unfold addressState; exact Regs.get_set_same z.regs .rsi (argAddress z b), preserves_arg _ _ _ _ _ (.inl rfl)]
  · intro _ absent; contradiction
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp only [addressState, argumentCodes, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      BitVec.ofNat_add, BitVec.add_assoc]

private theorem prepared_ternary (off : Nat) (a b c : Operand) (s : Cpu) (live : s.ms = none) :
    Prepared off [a,b,c] s (execute (argumentCodes off [a,b,c]) s) := by
  let current := execute (argumentCodes off [a,b]) s
  have ready := prepared_binary off a b s live
  change Prepared off [a,b,c] s (step (address off .rdx c) current)
  rw [address_effect _ _ _ _ (ready.live.trans live)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ready.live, ready.memory, ?_⟩
  · intro x h
    simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.arg0 x h
  · intro x h
    simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.arg1 x h
  · intro x eq
    obtain rfl : c = x := Option.some.inj eq
    have same : argAddress current c = argAddress s c := by
      change argAddress (step (address off .rsi b) (step (address off .rdi a) s)) c = _
      rw [address_effect s _ _ _ live, address_effect _ _ _ _ (show (addressState s off .rdi a).ms = none from live),
        preserves_arg _ _ _ _ _ (.inr (.inl rfl)), preserves_arg _ _ _ _ _ (.inl rfl)]
    change (current.regs.set .rdx (argAddress current c)).get .rdx = argAddress s c
    exact (Regs.get_set_same _ _ _).trans same
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.input
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.output
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.stack
  · change current.rip + BitVec.ofNat 64 (address off .rdx c).len = _
    rw [ready.pc]
    simp only [argumentCodes, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      BitVec.ofNat_add, BitVec.add_assoc]

theorem prepared (site : Site) (off : Nat) (s : Cpu) (live : s.ms = none) :
    Prepared off site.arguments s (execute (arguments site off) s) := by
  rcases site with ⟨i, op⟩
  cases op
  · exact prepared_binary _ _ _ _ live
  · exact prepared_ternary _ _ _ _ _ live
  · exact prepared_ternary _ _ _ _ _ live
  · exact prepared_ternary _ _ _ _ _ live
  · exact prepared_binary _ _ _ _ live
  · exact prepared_binary _ _ _ _ live

end Crypto.BlsFp6Inverse.X86_64
