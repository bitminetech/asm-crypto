import Proofs.X25519.LinkedLayout
import Proofs.X25519.ScalarBits
import Proofs.X25519Cswap.X86Serial

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)

def copyIndex : Instr := ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
def wordIndex : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 6), 4⟩
def scalarOperand : Ea := {base := some .rsp, index := some .rax, scale := .s8}
def fetchLimb : Instr := ⟨.mov .q (.reg .r14) (.mem scalarOperand), 4⟩
def copyCount : Instr := ⟨.mov .d (.reg .rcx) (.reg .r12), 3⟩
def shiftLimb : Instr := ⟨.shift .shr .q (.reg .r14) .cl, 3⟩
def maskBit : Instr := ⟨.bin .and .d (.reg .r14) (.imm 1), 4⟩
def xorPrevious : Instr := ⟨.bin .xor .q (.reg .r13) (.reg .r14), 3⟩
def copyMask : Instr := ⟨.mov .q (.reg .rbx) (.reg .r13), 3⟩
def negateMask : Instr := ⟨.un .neg .q (.reg .rbx), 3⟩

def indexCode : List Instr := [copyIndex, wordIndex]
def wordCode : List Instr := [fetchLimb, copyCount]

set_option maxRecDepth 16384 in
theorem mask_bytes :
    ([231, 234, 238, 242, 245, 248, 252, 255, 258] : List Nat).mapM decodeAt =
      some (indexCode ++ wordCode ++ [shiftLimb, maskBit, xorPrevious, copyMask, negateMask]) := by
  decide +kernel

private abbrev stateView (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

@[local simp] private theorem qMask (word : Val) : word &&& Size.q.mask = word := BitVec.and_allOnes

private theorem copy_index (s : Cpu) (live : s.ms = none) :
    stateView (step copyIndex s) =
      (s.regs.set .rax (s.regs.get .r12), s.rip + 3, s.mem, none) := by
  simp [stateView, copyIndex, step_mov, live, wellFormed2, Operand.isMem, Operand.locked,
    Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc]

set_option maxHeartbeats 1000000 in
private theorem shift_index (s : Cpu) (live : s.ms = none) :
    stateView (step wordIndex s) =
      (s.regs.set .rax (s.regs.get .rax >>> (6 : Nat)), s.rip + 4, s.mem, none) := by
  simp (config := {decide := true}) [stateView, wordIndex, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Flags.shiftCount, Value.writeView, Value.trunc]

theorem index_effect (s : Cpu) (live : s.ms = none) :
    stateView (execute indexCode s) =
      (s.regs.set .rax (s.regs.get .r12 >>> (6 : Nat)), s.rip + 7, s.mem, none) := by
  let copied := step copyIndex s
  have fields := copy_index s live
  have copiedLive : copied.ms = none := congrArg (fun x => x.2.2.2) fields
  have regs : copied.regs = s.regs.set .rax (s.regs.get .r12) := congrArg Prod.fst fields
  have pc : copied.rip = s.rip + 3 := congrArg (fun x => x.2.1) fields
  have mem : copied.mem = s.mem := congrArg (fun x => x.2.2.1) fields
  change stateView (step wordIndex copied) = _
  rw [shift_index _ copiedLive, regs, pc, mem, Regs.get_set_same, Regs.set_set_same, BitVec.add_assoc]
  rfl

def limbAddress (s : Cpu) (index : Nat) : Val :=
  s.regs.get .rsp + BitVec.ofNat 64 (8 * (index / 64))

theorem scalar_address (s : Cpu) (live : s.ms = none) (i : Fin 255)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) (rip : Val) :
    scalarOperand.addr (execute indexCode s) rip = limbAddress s i.val := by
  have viewed := congrArg Prod.fst (index_effect s live)
  change (execute indexCode s).regs = _ at viewed
  simp (config := {decide := true}) only [scalarOperand, Ea.addr, Ea.offset, viewed, Regs.get_set_ne,
    Regs.get_set_same, Scale.toVal, limbAddress, if_false]
  rw [counter]
  have fit : i.val < 2 ^ 64 := by have := i.isLt; omega
  have divided : BitVec.ofNat 64 i.val >>> (6 : Nat) = BitVec.ofNat 64 (i.val / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : i.val / 64 < 2 ^ 64)]
  rw [divided, BitVec.ofNat_mul]
  change s.regs.get .rsp + BitVec.ofNat 64 (i.val / 64) * 8#64 + 0#64 =
    s.regs.get .rsp + 8#64 * BitVec.ofNat 64 (i.val / 64)
  rw [BitVec.add_zero, BitVec.mul_comm]

end Crypto.X25519.Ladder.X86_64
