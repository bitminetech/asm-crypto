import Proofs.BlsFp12MulLine.X86Entry

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

theorem out_instruction (site : Site) :
    arguments site = address .rdi (baseReg site.destination) site.destination.offset ::
      ([.rsi, .rdx].zip (site.firstArg :: site.secondArg.toList)).map
        (fun (r, operand) => address r (baseReg operand) operand.offset) := rfl

def callArguments (site : Site) (s : Cpu) := execute (arguments site) s

structure Prepared (site : Site) (s t : Cpu) : Prop where
  output : t.regs.get .rdi = s.regs.get (baseReg site.destination) + BitVec.ofNat 64 site.destination.offset
  first : t.regs.get .rsi = s.regs.get (baseReg site.firstArg) +
    BitVec.ofNat 64 site.firstArg.offset
  second : ∀ b, site.secondArg = some b →
    t.regs.get .rdx = s.regs.get (baseReg b) + BitVec.ofNat 64 b.offset
  dst : t.regs.get .rbx = s.regs.get .rbx
  left : t.regs.get .rbp = s.regs.get .rbp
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
  have apart : dst ≠ baseReg a := by
    rcases safe with rfl | rfl | rfl <;> cases a
    all_goals first | (simp only [baseReg]; decide) | (rename_i d; cases d <;> simp only [baseReg] <;> decide)
  exact Regs.get_set_ne _ _ _ _ apart

private theorem binary (site : Site) (a b : Operand)
    (h : site.firstArg = a)
    (k : site.secondArg = some b)
    (code : arguments site = [address .rdi (baseReg site.destination) site.destination.offset,
      address .rsi (baseReg a) a.offset, address .rdx (baseReg b) b.offset]) (s : Cpu) (live : s.ms = none) :
    Prepared site s (callArguments site s) := by
  unfold callArguments
  rw [code]
  change Prepared site s
    (step (address .rdx (baseReg b) b.offset)
      (step (address .rsi (baseReg a) a.offset) (step (address .rdi (baseReg site.destination) site.destination.offset) s)))
  let q := addrState s .rdi (baseReg site.destination) site.destination.offset
  let u := addrState q .rsi (baseReg a) a.offset
  rw [address_effect s .rdi _ _ live,
    address_effect q .rsi (baseReg a) a.offset live,
    address_effect u .rdx (baseReg b) b.offset live]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne, Regs.get_set_same]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne, Regs.get_set_same, h, preserves_base _ _ _ _ (Or.inl rfl)]
  · intro x found
    obtain rfl := Option.some.inj (k.symm.trans found)
    simp only [addrState, u, q, Regs.get_set_same]
    rw [preserves_base _ _ _ _ (Or.inr (Or.inl rfl)), preserves_base _ _ _ _ (Or.inl rfl)]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, u, q, Regs.get_set_ne]
  · simp only [argumentBytes, addrState, u, q, code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

private theorem unary (site : Site) (missing : site.secondArg = none) (s : Cpu) (live : s.ms = none) :
    Prepared site s (callArguments site s) := by
  have shape : arguments site = [address .rdi (baseReg site.destination) site.destination.offset,
      address .rsi (baseReg site.firstArg) site.firstArg.offset] := by
    simp [out_instruction, missing]
  unfold callArguments
  rw [shape]
  let a := site.firstArg
  change Prepared site s
    (step (address .rsi (baseReg a) a.offset) (step (address .rdi (baseReg site.destination) site.destination.offset) s))
  let q := addrState s .rdi (baseReg site.destination) site.destination.offset
  rw [address_effect s .rdi _ _ live,
    address_effect q .rsi (baseReg a) a.offset live]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne, Regs.get_set_same]
  · simp only [addrState, q]
    rw [Regs.get_set_same, preserves_base _ _ _ _ (Or.inl rfl)]
  · intro b found
    rw [missing] at found
    cases found
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp (config := {decide := true}) [addrState, q, Regs.get_set_ne]
  · simp only [argumentBytes, addrState, q, shape,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]
    all_goals rfl

theorem prepare (site : Site) (s : Cpu) (live : s.ms = none) :
    Prepared site s (callArguments site s) := by
  cases second : site.secondArg with
  | none => exact unary site second s live
  | some y =>
    apply binary site site.firstArg y rfl second _ s live
    simp [out_instruction, second]

end Crypto.BlsFp12MulLine.X86_64
