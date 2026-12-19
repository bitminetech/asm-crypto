import Proofs.Secp256k1Sign.X86Gate

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Secp256k1.PublicKey (valid orderWords limbOr accept_limbs)
open ECDH.X86_64 (combine)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 1250000

def carry : Instr := ⟨.bin .sbb .d (.reg .rbp) (.reg .rbp), 2⟩

def bindFlag : List Instr :=
  [⟨.setcc .ne (.reg .rax), 3⟩,
   ⟨.bin .and .d (.reg .rbp) (.imm 1), 3⟩,
   ⟨.bin .and .b (.reg .rbp) (.reg .rax), 3⟩]

def replaceZero : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.lea .d .rdx (fromReg .rax 1), 3⟩,
   ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩,
   ⟨.cmov .e .q .r8 (.reg .rdx), 4⟩,
   ⟨.cmov .e .q .r9 (.reg .rax), 4⟩,
   ⟨.cmov .e .q .r10 (.reg .rax), 4⟩,
   ⟨.cmov .e .q .r11 (.reg .rax), 4⟩]

def nonce := (((compareModulus ++ [carry]) ++ combine) ++ bindFlag) ++ replaceZero

theorem nonce_bytes (os) : span os 233 23 = nonce := by cases os <;> decide +kernel

structure Carried (s t : Cpu) : Prop where
  mask : t.regs.get .rbp = if s.flags.cf then 0xffffffff#64 else 0
  pc : t.rip = s.rip + 2#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rbp → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem carry_effect (s : Cpu) (live : s.ms = none) : Carried s (execute [carry] s) := by
  change Carried s (X86.step carry s)
  have shape : X86.step carry s =
      { s with
        regs := s.regs.set .rbp (Value.trunc .d (Flags.sbbResult .d (s.getReg .d .rbp) (s.getReg .d .rbp) s.flags.cf))
        flags := Flags.sbb .d (s.getReg .d .rbp) (s.getReg .d .rbp) s.flags.cf s.flags
        rip := s.rip + 2#64 } := by
    simp [carry, X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView]
  rw [shape]
  refine ⟨?_, rfl, rfl, ?_, live⟩
  · cases s.flags.cf <;> simp [Regs.get_set_same, Flags.sbbResult, Flags.carryVal, Value.trunc, Size.mask]
  · intro r h
    simp [Regs.get_set_ne, h.symm]

structure Bound (s t : Cpu) (borrow : Bool) : Prop where
  flag : t.regs.get .rbp = if !s.flags.zf && borrow then 1 else 0
  pc : t.rip = s.rip + 9#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rbp → r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem bind_effect (s : Cpu) (live : s.ms = none) (borrow : Bool)
    (h : s.regs.get .rbp = if borrow then 0xffffffff#64 else 0) :
    Bound s (execute bindFlag s) borrow := by
  simp only [bindFlag, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, Op.lockIllegal,
    Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne, Cpu.undefBit, h,
    Cc.eval, Value.writeView, Value.trunc, Size.mask, BitVec.add_assoc]
  refine ⟨?_, rfl, rfl, ?_, rfl⟩
  · cases s.flags.zf <;> cases borrow <;> simp [Regs.get_set_same, Value.writeView, Value.trunc, Size.mask] <;> bv_kernel
  · intro r bp ax
    simp [Regs.get_set_ne, bp.symm, ax.symm]

structure Replaced (s t : Cpu) (b : Bool) : Prop where
  words : limbs t = if b then limbs s else ⟨1,0,0,0⟩
  flag : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 23#64
  memory : t.mem = s.mem
  regs : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 →
    t.regs.get r = s.regs.get r
  live : t.ms = none

theorem replace_effect (s : Cpu) (live : s.ms = none) (b : Bool)
    (h : s.regs.get .rbp = if b then 1 else 0) :
    Replaced s (execute replaceZero s) b := by
  simp only [replaceZero, execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) [X86.step, Cpu.stopped,
    live, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_same,
    Regs.get_set_ne, Cpu.undefBit, h, Cc.eval, Value.writeView, Value.trunc, Size.mask,
    BitVec.add_assoc, Ea.addr, Ea.offset, fromReg, Flags.logic, Flags.fromResult, Value.isZero]
  refine ⟨?_, ?_, rfl, rfl, ?_, rfl⟩
  · have allOnes (x : Val) : x &&& 18446744073709551615#64 = x := by bv_kernel
    cases b <;> simp (config := {decide := true}) [limbs, Regs.get_set_ne, Regs.get_set_same, allOnes]
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · intro r ax dx i j k l
    simp [Regs.get_set_ne, ax.symm, dx.symm, i.symm, j.symm, k.symm, l.symm]

end Crypto.Secp256k1.Sign.X86_64
