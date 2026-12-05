import Proofs.BlsFp12CyclotomicSquare.RISCVInvocation

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero reg_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (scalar)

def callArguments (site : Site) (s : CPU) := runDecoded (arguments site) s

def enterSite (site : Site) (offset : Nat) (s : CPU) := (call site offset).step (callArguments site s)

structure Prepared (site : Site) (s t : CPU) : Prop where
  output : t.reg 10#5 = s.reg (outputReg site.destination) + BitVec.ofNat 64 (site.destination.offset)
  first : t.reg 11#5 = s.reg (baseReg (site.operation.first)) +
    BitVec.ofNat 64 (site.operation.first).offset
  second : ∀ b, site.operation.second = some b →
    t.reg 12#5 = s.reg (baseReg b) + BitVec.ofNat 64 b.offset
  dst : t.reg 9#5 = s.reg 9#5
  left : t.reg 18#5 = s.reg 18#5
  stack : t.reg 2#5 = s.reg 2#5
  mem : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (argumentBytes site)

private def addrState (s : CPU) (dst src : Reg) (off : Nat) : CPU :=
  (s.advance (address dst src off).width).put dst (s.reg src + BitVec.ofNat 64 off)

private theorem address_effect (s : CPU) (dst src : Reg) (off : Nat) :
    (address dst src off).step s = addrState s dst src off := by
  unfold address
  split
  · rename_i zero
    subst off
    simp only [addrState, address, if_true, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    change (s.advance 2).put dst (s.reg 0#5 + s.reg src) = _
    rw [show s.reg 0#5 = 0#64 from reg_zero s, BitVec.zero_add]
    rfl
  · rename_i nonzero
    simp only [addrState, address, if_neg nonzero]
    split <;> rfl

private theorem preserves_base (s : CPU) (a : Operand) (dst src : Reg) (off : Nat)
    (safe : dst = 10#5 ∨ dst = 11#5 ∨ dst = 12#5) :
    (addrState s dst src off).reg (baseReg a) = s.reg (baseReg a) := by
  rcases safe with rfl | rfl | rfl <;> cases a
  all_goals simp [addrState, baseReg, reg_put, reg_advance]

private theorem binary (site : Site) (a b : Operand) (s : CPU)
    (h : site.operation.first = a)
    (k : site.operation.second = some b)
    (code : arguments site = [address 10#5 (outputReg site.destination) (site.destination.offset),
      address 11#5 (baseReg a) a.offset, address 12#5 (baseReg b) b.offset]) :
    Prepared site s (callArguments site s) := by
  unfold callArguments
  rw [code]
  change Prepared site s
    ((address 12#5 (baseReg b) b.offset).step
      ((address 11#5 (baseReg a) a.offset).step ((address 10#5 (outputReg site.destination) (site.destination.offset)).step s)))
  rw [address_effect, address_effect, address_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [addrState, reg_put, reg_advance]
  · rw [h]
    have source := preserves_base s a 10#5 (outputReg site.destination) (site.destination.offset) (.inl rfl)
    simp only [addrState] at source
    simp [addrState, reg_put, reg_advance, source]
  · intro rb eq
    obtain rfl := Option.some.inj (k.symm.trans eq)
    change (addrState (addrState (addrState s 10#5 (outputReg site.destination) (site.destination.offset))
      11#5 (baseReg a) a.offset) 12#5 (baseReg b) b.offset).reg 12#5 = _
    rw [show ∀ q : CPU, (addrState q 12#5 (baseReg b) b.offset).reg 12#5 =
      q.reg (baseReg b) + BitVec.ofNat 64 b.offset from fun q => by simp [addrState, reg_put, reg_advance]]
    rw [preserves_base _ _ _ _ _ (.inr (.inl rfl)), preserves_base _ _ _ _ _ (.inl rfl)]
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp only [argumentBytes, code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc, addrState,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]

private theorem unary (site : Site) (missing : site.operation.second = none) (s : CPU) :
    Prepared site s (callArguments site s) := by
  have code : arguments site = [address 10 (outputReg site.destination) site.destination.offset,
      address 11 (baseReg site.operation.first) site.operation.first.offset] := by simp [arguments, missing]
  unfold callArguments
  rw [code]
  let a := site.operation.first
  change Prepared site s
    ((address 11#5 (baseReg a) a.offset).step
      ((address 10#5 (outputReg site.destination) site.destination.offset).step s))
  rw [address_effect, address_effect]
  have source := preserves_base s a 10#5 (outputReg site.destination) site.destination.offset (.inl rfl)
  simp only [addrState] at source
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [addrState, reg_put, reg_advance]
  · change _ = s.reg (baseReg a) + BitVec.ofNat 64 a.offset
    simp [addrState, reg_put, reg_advance, source]
  · intro b h
    rw [missing] at h
    cases h
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp only [argumentBytes, code, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc, addrState,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]
    rfl

theorem prepare (site : Site) (s : CPU) : Prepared site s (callArguments site s) := by
  cases second : site.operation.second with
  | none => exact unary site second s
  | some b =>
    apply binary site site.operation.first b s rfl second _
    simp [arguments, second]

theorem call_state (site : Site) (offset : Nat) (s : CPU) :
    (call site offset).step s =
      { (s.put 1#5 (s.pc + 4#64)) with
        pc := s.pc + BitVec.ofInt 64 (site.operation.callee.rvDelta - offset) } := rfl

theorem call_pc {site : Site} {offset : Nat} {start atCall : CPU}
    (pc : atCall.pc = start.pc + BitVec.ofNat 64 offset) :
    ((call site offset).step atCall).pc = (anchor start site.operation.callee).pc := by
  rw [call_state]
  change atCall.pc + _ = start.pc + _
  rw [pc, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

end Crypto.BlsFp12CyclotomicSquare.RISCV64
