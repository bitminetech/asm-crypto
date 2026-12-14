import Proofs.BlsFp12CyclotomicPow.X86Dispatch
import Proofs.BlsFp12CyclotomicPow.X86Straight
import Proofs.BlsFp12CyclotomicPow.X86Control

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)

def Child.arguments : Child → List Instr
  | .square => squareArgs
  | .multiply => multiplyArgs

def Child.argOffset : Child → Nat
  | .square => 0x252
  | .multiply => 0x26b

def Child.instructionOffset : Child → Nat
  | .square => 0x259
  | .multiply => 0x276

structure ArgsEffect (s out : Cpu) (square : Bool) : Prop where
  dst : out.regs.get .rdi = if square then s.regs.get .rbx else s.regs.get .rsp
  src : out.regs.get .rsi = if square then s.regs.get .rsp else s.regs.get .rbp
  rhs : square = false → out.regs.get .rdx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  mem : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + (if square then 7#64 else 11#64)

private theorem square_shape (s : Cpu) (live : s.ms = none) :
    execute squareArgs s = {s with
      regs := (s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rsp)
      rip := s.rip + 7#64} := by
  simp (config := {decide := true}) [squareArgs, execute, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_assoc, Regs.get_set_ne]

private theorem multiply_shape (s : Cpu) (live : s.ms = none) :
    execute multiplyArgs s =
      {s with
        regs := ((s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .rbp)).set .rdx (s.regs.get .rbx)
        rip := s.rip + 11#64} := by
  unfold multiplyArgs
  simp (config := {decide := true}) [execute, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Cpu.getReg, BitVec.add_assoc, Regs.get_set_ne]

theorem square_effect (s : Cpu) (live : s.ms = none) : ArgsEffect s (execute squareArgs s) true := by
  rw [square_shape s live]
  refine ⟨?_, ?_, by simp, ?_, ?_, rfl, live, rfl⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro i
    fin_cases i <;> simp (config := {decide := true}) [Crypto.X86_64.savedReg, Regs.get_set_ne]

theorem multiply_effect (s : Cpu) (live : s.ms = none) : ArgsEffect s (execute multiplyArgs s) false := by
  rw [multiply_shape s live]
  refine ⟨?_, ?_, by intro _; simp, ?_, ?_, rfl, live, rfl⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro i
    fin_cases i <;> simp (config := {decide := true}) [Crypto.X86_64.savedReg, Regs.get_set_ne]

theorem square_grants (a : Authority) (s : Cpu) : Grants a squareArgs s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem multiply_grants (a : Authority) (s : Cpu) : Grants a multiplyArgs s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem test_grants (a : Authority) (s : Cpu) : Grants a testArgs s := by
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem test_args (s : Cpu) (i : Fin 64) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    execute testArgs s = {s with
      regs := (s.regs.set .rax (s.regs.get .r12)).set .rcx (BitVec.ofNat 64 i.val)
      rip := s.rip + 6#64} := by
  have slim : ((BitVec.ofNat 64 i.val).setWidth 32).setWidth 64 = BitVec.ofNat 64 i.val := by
    apply BitVec.eq_of_toNat_eq
    have h := i.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega : i.val < 2^64), Nat.mod_eq_of_lt (by omega : i.val < 2^32),
      Nat.mod_eq_of_lt (by omega : i.val < 2^64)]
  let mid := {s with regs := s.regs.set .rax (s.regs.get .r12), rip := s.rip + 3#64}
  have first : step (Crypto.KzgBitReversal.X86_64.move .rax .r12) s = mid :=
    Crypto.HMACSHA256.X86_64.move_reg _ _ _ _ live
  change step ⟨.mov .d (.reg .rcx) (.reg .r13), 3⟩
    (step (Crypto.KzgBitReversal.X86_64.move .rax .r12) s) = _
  rw [first]
  have ready : mid.ms = none := live
  have unchanged : mid.regs.get .r13 = BitVec.ofNat 64 i.val := by
    simpa (config := {decide := true}) [mid, Regs.get_set_ne] using counter
  simp [step, Cpu.stopped, ready, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc, Value.writeView, unchanged, slim]
  have masked : BitVec.ofNat 64 i.val &&& Size.d.mask &&& Size.d.mask = BitVec.ofNat 64 i.val := by
    rw [BitVec.and_assoc, BitVec.and_self]
    apply BitVec.eq_of_toNat_eq
    have h := i.isLt
    rw [BitVec.toNat_and]
    change (BitVec.ofNat 64 i.val).toNat &&& (2^32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64)]
    omega
  simp [mid, BitVec.add_assoc, masked, live]

end Crypto.BlsFp12CyclotomicPow.X86_64
