import Proofs.BlsFp12Mul.X86Entry

namespace Crypto.BlsFp12Mul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def Operation.firstArg : Operation → Operand
  | .multiply a _ | .add a _ | .subtract a _ | .rotate a => a

def Operation.secondArg : Operation → Option Operand
  | .multiply _ b | .add _ b | .subtract _ b => some b
  | .rotate _ => none

def outReg : Output → GPR
  | .scratch _ => .rsp
  | .low => .rbx

def outOffset : Output → Nat
  | .scratch i => 288 * i.val
  | .low => 0

theorem out_instruction (site : Site) :
    arguments site = address .rdi (outReg site.output) (outOffset site.output) ::
      ([.rsi, .rdx].zip site.operation.inputs).map (fun (r, operand) => address r (baseReg operand) operand.offset) := by
  rcases site with ⟨dst, _⟩
  cases dst <;> rfl

def callArguments (site : Site) (s : Cpu) := execute (arguments site) s

structure Prepared (site : Site) (s t : Cpu) : Prop where
  output : t.regs.get .rdi = s.regs.get (outReg site.output) + BitVec.ofNat 64 (outOffset site.output)
  first : t.regs.get .rsi = s.regs.get (baseReg (Operation.firstArg site.operation)) +
    BitVec.ofNat 64 (Operation.firstArg site.operation).offset
  second : ∀ b, Operation.secondArg site.operation = some b →
    t.regs.get .rdx = s.regs.get (baseReg b) + BitVec.ofNat 64 b.offset
  dst : t.regs.get .rbx = s.regs.get .rbx
  left : t.regs.get .rbp = s.regs.get .rbp
  right : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = s.ms
  pc : t.rip = s.rip + BitVec.ofNat 64 (argumentBytes site)

private def addrState (s : Cpu) (dst src : GPR) (off : Nat) : Cpu :=
  { s with
    regs := s.regs.set dst (s.regs.get src + BitVec.ofNat 64 off)
    rip := s.rip + BitVec.ofNat 64 (address dst src off).len }

private theorem address_effect (s : Cpu) (dst src : GPR) (off : Nat) (live : s.ms = none) :
    step (address dst src off) s = addrState s dst src off := by
  unfold address addrState
  exact lea_reg _ _ _ _ _ live

private theorem preserves_base (regs : Regs) (a : Operand) (dst : GPR) (v : Val)
    (safe : dst = .rdi ∨ dst = .rsi ∨ dst = .rdx) :
    (regs.set dst v).get (baseReg a) = regs.get (baseReg a) := by
  rcases safe with rfl | rfl | rfl <;> cases a <;>
    exact Regs.get_set_ne _ _ _ _ (by decide +revert)

private theorem binary (site : Site) (a b : Operand)
    (h : Operation.firstArg site.operation = a)
    (k : Operation.secondArg site.operation = some b)
    (code : arguments site = [address .rdi (outReg site.output) (outOffset site.output),
      address .rsi (baseReg a) a.offset, address .rdx (baseReg b) b.offset]) (s : Cpu) (live : s.ms = none) :
    Prepared site s (callArguments site s) := by
  unfold callArguments
  rw [code]
  change Prepared site s
    (step (address .rdx (baseReg b) b.offset)
      (step (address .rsi (baseReg a) a.offset) (step (address .rdi (outReg site.output) (outOffset site.output)) s)))
  let q := addrState s .rdi (outReg site.output) (outOffset site.output)
  let u := addrState q .rsi (baseReg a) a.offset
  rw [address_effect s .rdi _ _ live,
    address_effect q .rsi (baseReg a) a.offset live,
    address_effect u .rdx (baseReg b) b.offset live]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne, Regs.get_set_same]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne, Regs.get_set_same, h, preserves_base _ _ _ _ (Or.inl rfl)]
  · intro x found
    obtain rfl := Option.some.inj (k.symm.trans found)
    simp only [addrState, u, q, Regs.get_set_same]
    rw [preserves_base _ _ _ _ (Or.inr (Or.inl rfl)), preserves_base _ _ _ _ (Or.inl rfl)]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp only [argumentBytes, addrState, u, q, code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

private theorem unary (i : Output) (a : Operand) (s : Cpu) (live : s.ms = none) :
    Prepared ⟨i, .rotate a⟩ s (callArguments ⟨i, .rotate a⟩ s) := by
  unfold callArguments
  rw [out_instruction]
  change Prepared ⟨i, .rotate a⟩ s
    (step (address .rsi (baseReg a) a.offset) (step (address .rdi (outReg i) (outOffset i)) s))
  let q := addrState s .rdi (outReg i) (outOffset i)
  rw [address_effect s .rdi _ _ live,
    address_effect q .rsi (baseReg a) a.offset live]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne, Regs.get_set_same]
  · simp only [addrState, q]
    rw [Regs.get_set_same, preserves_base _ _ _ _ (Or.inl rfl)]
    rfl
  · intro b found
    cases found
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp only [argumentBytes, addrState, q, out_instruction, Operation.inputs, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

theorem prepare (site : Site) (s : Cpu) (live : s.ms = none) :
    Prepared site s (callArguments site s) := by
  rcases site with ⟨i, op⟩
  cases op
  · exact binary _ _ _ rfl rfl (out_instruction _) _ live
  · exact binary _ _ _ rfl rfl (out_instruction _) _ live
  · exact binary _ _ _ rfl rfl (out_instruction _) _ live
  · exact unary _ _ _ live

end Crypto.BlsFp12Mul.X86_64
