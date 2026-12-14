import Proofs.BlsFp12MulStandard.X86Invocation
import Proofs.BlsFp2Neg.X86Entry

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

structure Pointers (origin current : Cpu) : Prop where
  input : current.regs.get .rbp = ((layout origin).base .input)
  other : current.regs.get .r12 = ((layout origin).base .other)
  output : current.regs.get .rbx = ((layout origin).base .result)
  work : current.regs.get .rsp = ((layout origin).base .scratch)

def argAddress (s : Cpu) (op : Pointer) : Val :=
  s.regs.get (baseRegister op.group) + BitVec.ofNat 64 op.offset

private theorem pointer_offset (p : Pointer) : p.offset = (if p.group = .sums then 576 + 288 * p.index.val else 288 * p.index.val) := by
  cases p with
  | source x => cases x <;> rfl
  | target x => cases x <;> rfl

theorem Pointers.address {origin current : Cpu} (p : Pointers origin current) (op : Pointer) :
    argAddress current op = op.address (layout origin) := by
  unfold argAddress Pointer.address Layout.address
  rw [pointer_offset]
  cases op.group <;> simp only [show (Group.input = Group.sums) = False by decide,
    show (Group.scratch = Group.sums) = False by decide, show (Group.other = Group.sums) = False by decide,
    show (Group.result = Group.sums) = False by decide, if_false, if_true]
  · rw [baseRegister, p.input]
  · rw [baseRegister, p.other]
  · rw [baseRegister, p.work]
  · rw [baseRegister, p.work]
    simp [layout, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [baseRegister, p.output]

def addressState (s : Cpu) (reg : GPR) (op : Pointer) : Cpu :=
  {s with regs := s.regs.set reg (argAddress s op), rip := s.rip + BitVec.ofNat 64 (address reg op).len}

theorem address_effect (s : Cpu) (reg : GPR) (op : Pointer) (live : s.ms = none) :
    step (address reg op) s = addressState s reg op := by
  unfold addressState argAddress address Crypto.BlsFp6Mul.X86_64.address
  exact lea_reg _ _ _ _ _ live

private theorem preserves_arg (s : Cpu) (reg : GPR) (a b : Pointer)
    (safe : reg = .rdi ∨ reg = .rsi ∨ reg = .rdx) :
    argAddress (addressState s reg a) b = argAddress s b := by
  rcases safe with rfl | rfl | rfl <;> cases grp : b.group <;>
    simp (config := {decide := true}) [argAddress, addressState, grp, baseRegister, Regs.get_set_ne]

def argumentCodes (args : List Pointer) : List Instr :=
  (List.zip [GPR.rdi, .rsi, .rdx] args).map fun (reg, op) => address reg op

structure Prepared (args : List Pointer) (s t : Cpu) : Prop where
  arg0 : ∀ a, args[0]? = some a → t.regs.get .rdi = argAddress s a
  arg1 : ∀ a, args[1]? = some a → t.regs.get .rsi = argAddress s a
  arg2 : ∀ a, args[2]? = some a → t.regs.get .rdx = argAddress s a
  input : t.regs.get .rbp = s.regs.get .rbp
  other : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = s.ms
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (((argumentCodes args).map Instr.len).sum)

private theorem prepared_binary (a b : Pointer) (s : Cpu) (live : s.ms = none) :
    Prepared [a,b] s (execute (argumentCodes [a,b]) s) := by
  change Prepared [a,b] s (step (address .rsi b) (step (address .rdi a) s))
  rw [address_effect s _ _ live, address_effect _ _ _ (show (addressState s .rdi a).ms = none from live)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro x eq
    obtain rfl : a = x := Option.some.inj eq
    simp (config := {decide := true}) [addressState, Regs.get_set_ne, Regs.get_set_same]
  · intro x eq
    obtain rfl : b = x := Option.some.inj eq
    rw [show ∀ z : Cpu, (addressState z .rsi b).regs.get .rsi = argAddress z b from
      fun z => by unfold addressState; exact Regs.get_set_same z.regs .rsi (argAddress z b), preserves_arg _ _ _ _ (.inl rfl)]
  · intro _ absent; contradiction
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp (config := {decide := true}) [addressState, Regs.get_set_ne]
  · simp only [addressState, argumentCodes, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      BitVec.ofNat_add, BitVec.add_assoc]

private theorem prepared_ternary (a b c : Pointer) (s : Cpu) (live : s.ms = none) :
    Prepared [a,b,c] s (execute (argumentCodes [a,b,c]) s) := by
  let current := execute (argumentCodes [a,b]) s
  have ready := prepared_binary a b s live
  change Prepared [a,b,c] s (step (address .rdx c) current)
  rw [address_effect _ _ _ (ready.live.trans live)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ready.live, ready.memory, ?_⟩
  · intro x h
    simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.arg0 x h
  · intro x h
    simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.arg1 x h
  · intro x eq
    obtain rfl : c = x := Option.some.inj eq
    have same : argAddress current c = argAddress s c := by
      change argAddress (step (address .rsi b) (step (address .rdi a) s)) c = _
      rw [address_effect s _ _ live, address_effect _ _ _ (show (addressState s .rdi a).ms = none from live),
        preserves_arg _ _ _ _ (.inr (.inl rfl)), preserves_arg _ _ _ _ (.inl rfl)]
    change (current.regs.set .rdx (argAddress current c)).get .rdx = argAddress s c
    exact (Regs.get_set_same _ _ _).trans same
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.input
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.other
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.output
  · simpa (config := {decide := true}) [addressState, Regs.get_set_ne] using ready.stack
  · change current.rip + BitVec.ofNat 64 (address .rdx c).len = _
    rw [ready.pc]
    simp only [argumentCodes, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      BitVec.ofNat_add, BitVec.add_assoc]

theorem prepared (site : Site) (s : Cpu) (live : s.ms = none) :
    Prepared site.arguments s (execute (arguments site) s) := by
  rcases site with ⟨i, op⟩
  cases op
  · exact prepared_ternary _ _ _ _ live
  · exact prepared_ternary _ _ _ _ live
  · exact prepared_binary _ _ _ live
  · exact prepared_ternary _ _ _ _ live

end Crypto.BlsFp12MulStandard.X86_64
