import X86.Theorems
import Reference.AES128GHASH.Nist

namespace AES128GHASH.X86_64

open X86

inductive BodyInstruction where
  | move (d r : GPR)
  | constant (d : GPR) (value : Val)
  | band (d r : GPR)
  | bxor (d r : GPR)
  | andOne
  | neg
  | sar63
  | shl1
  | shr1
  | shld1
  | shrd1

def BodyInstruction.encoded : BodyInstruction → Instr
  | .move d r => ⟨.mov .q (.reg d) (.reg r), 3⟩
  | .constant d v => ⟨.mov .q (.reg d) (.imm v), 10⟩
  | .band d r => ⟨.bin .and .q (.reg d) (.reg r), 3⟩
  | .bxor d r => ⟨.bin .xor .q (.reg d) (.reg r), 3⟩
  | .andOne => ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩
  | .neg => ⟨.un .neg .q (.reg .rax), 3⟩
  | .sar63 => ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩
  | .shl1 => ⟨.shift .shl .q (.reg .r9) (.imm8 1), 3⟩
  | .shr1 => ⟨.shift .shr .q (.reg .r14) (.imm8 1), 3⟩
  | .shld1 => ⟨.dshift .shld .q (.reg .r8) .r9 (.imm8 1), 5⟩
  | .shrd1 => ⟨.dshift .shrd .q (.reg .r15) .r14 (.imm8 1), 5⟩

def BodyInstruction.onRegisters (i : BodyInstruction) (r : Regs) : Regs :=
  match i with
  | .move d a => r.set d (r.get a)
  | .constant d v => r.set d v
  | .band d a => r.set d (r.get d &&& r.get a)
  | .bxor d a => r.set d (r.get d ^^^ r.get a)
  | .andOne => r.set .rax (r.get .rax &&& 1)
  | .neg => r.set .rax (-r.get .rax)
  | .sar63 => r.set .rax ((r.get .rax).sshiftRight 63)
  | .shl1 => r.set .r9 (r.get .r9 <<< 1)
  | .shr1 => r.set .r14 (r.get .r14 >>> 1)
  | .shld1 => r.set .r8 ((r.get .r8 <<< 1) ||| (r.get .r9 >>> 63))
  | .shrd1 => r.set .r15 ((r.get .r15 >>> 1) ||| (r.get .r14 <<< 63))

private theorem sar63_result (x : Val) : Value.sar .q x 63 = x.sshiftRight 63 := by
  have mask : ~~~Size.q.mask = 0 := by decide
  simp [Value.sar, Value.signExt, Value.trunc_q, mask]

private theorem narrow_one (x : Val) :
    Value.trunc .d (Value.trunc .d x &&& Value.trunc .d 1#64) = x &&& 1#64 := by
  unfold Value.trunc
  simp only [BitVec.and_assoc]
  rfl

private theorem narrow_result (x : Val) : Value.trunc .d (x &&& 1#64) = x &&& 1#64 := by
  unfold Value.trunc
  rw [BitVec.and_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
set_option linter.unusedSimpArgs false in
theorem BodyInstruction.step_effect (i : BodyInstruction) (s : Cpu) (live : s.ms = none) :
    let out := X86.step i.encoded s
    out.regs = i.onRegisters s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 i.encoded.len := by
  have one : Flags.shiftCount .q (1#8) = 1 := by decide
  have sixtyThree : Flags.shiftCount .q (63#8) = 63 := by decide
  cases i <;>
    simp (config := {decide := true}) [BodyInstruction.encoded, BodyInstruction.onRegisters,
      X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.isImm,
      dshiftEncodable, dshiftMemUndefined, one, sixtyThree, Flags.dshiftRes, Flags.subResult,
      Value.trunc_q, Size.bits, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, sar63_result, narrow_one, narrow_result]

def bodyInstructions : List BodyInstruction :=
  [.move .rax .r8, .sar63, .shld1, .shl1, .move .rsi .r14, .band .rsi .rax, .bxor .r12 .rsi,
   .move .rsi .r15, .band .rsi .rax, .bxor .r13 .rsi, .move .rax .r15, .andOne, .neg,
   .shrd1, .shr1, .constant .rsi 0xe100000000000000#64, .band .rsi .rax, .bxor .r14 .rsi]

def run (is : List BodyInstruction) (s : Cpu) : Cpu :=
  is.foldl (fun state instr => X86.step instr.encoded state) s

def runRegs (is : List BodyInstruction) (r : Regs) : Regs :=
  is.foldl (fun state instr => instr.onRegisters state) r

theorem run_effect (is : List BodyInstruction) (s : Cpu) (live : s.ms = none) :
    let out := run is s
    out.regs = runRegs is s.regs ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 ((is.map (·.encoded.len)).sum) := by
  induction is generalizing s with
  | nil => exact ⟨rfl, rfl, live, by simp [run]⟩
  | cons i is ih =>
    obtain ⟨registers, memory, alive, position⟩ := i.step_effect s live
    obtain ⟨finished, finalMem, still, finalPC⟩ := ih (X86.step i.encoded s) alive
    refine ⟨?_, finalMem.trans memory, still, ?_⟩
    · simpa only [run, List.foldl_cons, runRegs, registers] using finished
    · simp only [run, List.foldl_cons, List.map_cons, List.sum_cons, BitVec.ofNat_add]
      rw [show (is.foldl (fun state instr => X86.step instr.encoded state) (X86.step i.encoded s)).rip = _ from finalPC,
        position, BitVec.add_assoc]

def values (r : Regs) : LimbsState :=
  ⟨⟨r.get .r8, r.get .r9⟩, ⟨r.get .r12, r.get .r13⟩, ⟨r.get .r14, r.get .r15⟩⟩

theorem body_regs (r : Regs) : values (runRegs bodyInstructions r) = AES128GHASH.step (values r) := by
  simp (config := {decide := true}) [values, AES128GHASH.step, bodyInstructions, runRegs, BodyInstruction.onRegisters,
    shiftInput, selectLimbs, shiftKey, Regs.get_set_same, Regs.get_set_ne]

theorem body_effect (s : Cpu) (live : s.ms = none) :
    let out := run bodyInstructions s
    values out.regs = AES128GHASH.step (values s.regs) ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.rip = s.rip + 66#64 := by
  obtain ⟨regs, mem, still, pc⟩ := run_effect bodyInstructions s live
  exact ⟨(congrArg values regs).trans (body_regs s.regs), mem, still, pc⟩

#print axioms body_effect
end AES128GHASH.X86_64
