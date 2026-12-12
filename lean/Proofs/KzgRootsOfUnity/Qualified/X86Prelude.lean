import Proofs.KzgRootsOfUnity.Qualified.X86Shift
import Proofs.KzgBitReversal.X86ScanBit

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)
open Crypto.KzgBitReversal.X86_64 (power_bsr)

def afterRootFrame (s : Cpu) : Cpu :=
  let p := saveSlots.foldl saveRegister s
  {p with
    regs := p.regs.set .rsp (p.regs.get .rsp - 72#64)
    flags := Flags.sub .q (p.regs.get .rsp) 72#64 p.flags
    rip := p.rip + 4#64}

theorem frame_effect (s : Cpu) (live : s.ms = none) :
    execute ((saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++
      [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩]) s = afterRootFrame s := by
  have pushes := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) s = _ at pushes
  rw [execute_append, pushes]
  let p := saveSlots.foldl saveRegister s
  have active : p.ms = none := live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ p = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, afterRootFrame, p, Value.trunc_q]

def enteredState (s : Cpu) : Cpu :=
  let frame := afterRootFrame s
  { frame with
    regs := (frame.regs.set .rbx (frame.regs.get .rsi)).set .rbp (frame.mem.readSize .q (frame.regs.get .rdi))
    rip := frame.rip + 6#64 }

attribute [local irreducible] afterRootFrame

theorem entered_effect (s : Cpu) (live : s.ms = none) : execute enter s = enteredState s := by
  change execute (((saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩]) ++
    [Crypto.Poly1305.X86_64.move .rbx .rsi, ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩]) s = _
  rw [execute_append, frame_effect s live]
  let frame := afterRootFrame s
  have frameLive : frame.ms = none := by
    unfold frame afterRootFrame
    exact live
  change X86.step ⟨.mov .q (.reg .rbp) (.mem {base := some .rdi}), 3⟩
    (X86.step (Crypto.Poly1305.X86_64.move .rbx .rsi) frame) = _
  let moved : Cpu := {frame with regs := frame.regs.set .rbx (frame.regs.get .rsi), rip := frame.rip + 3#64}
  have movedLive : moved.ms = none := frameLive
  have first : X86.step (Crypto.Poly1305.X86_64.move .rbx .rsi) frame = moved :=
    move_effect frame .rbx .rsi frameLive
  rw [first, step_mov_reg_mem _ _ _ movedLive rfl]
  simp (config := {decide := true}) [enteredState, frame, moved, Ea.addr, Ea.offset, Cpu.readMem,
    Cpu.setReg, Cpu.setRip, Value.writeView_q, BitVec.add_assoc]

theorem bsr_effect (s : Cpu) (bits : Nat) (fits : bits ≤ 32) (live : s.ms = none)
    (value : s.regs.get .rbp = BitVec.ofNat 64 (2 ^ bits)) :
    let out := step bsr s
    out.regs = s.regs.set .rcx (BitVec.ofNat 64 bits) ∧ out.rip = s.rip + 4#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  have bound : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have nonzero : BitVec.ofNat 64 (2 ^ bits) ≠ 0#64 := by
    intro h
    have zero := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, BitVec.toNat_zero] at zero
    exact (Nat.ne_of_gt (Nat.two_pow_pos bits)) zero
  simp (config := {decide := true}) [bsr, step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand,
    Cpu.getReg, Value.trunc_q, bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Value.isZero, value, nonzero, power_bsr bits (by omega)]

def poolAddress (base : Val) := base + BitVec.ofNat 64 x86ExponentOffset

theorem load_effect (s : Cpu) (r : GPR) (pc off : Nat) (base : Val) (live : s.ms = none)
    (placed : s.rip = base + BitVec.ofNat 64 pc) (forward : pc + 7 ≤ x86ExponentOffset + off) :
    X86.step (loadWord r off pc) s = {s with
      regs := s.regs.set r (s.mem.readSize .q (poolAddress base + BitVec.ofNat 64 off))
      rip := s.rip + 7#64} := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  have displacement : pc + 7 + (x86ExponentOffset + off - pc - 7) = x86ExponentOffset + off := by omega
  simp [Ea.addr, Ea.offset, Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView_q, Value.trunc_q,
    placed, poolAddress, BitVec.add_assoc, ← BitVec.ofNat_add, displacement, ← Nat.add_assoc]

theorem store_effect (s : Cpu) (r : GPR) (off width : Nat) (live : s.ms = none) :
    X86.step (storeWord r off width) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 off) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 width} := by
  rw [storeWord, step_mov_mem_reg _ _ _ live rfl]
  simp [Ea.addr, Ea.offset, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Value.trunc_q]

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
