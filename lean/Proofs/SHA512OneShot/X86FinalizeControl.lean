import Proofs.SHA512Block.X86SeedFinalImages
import Proofs.KzgCellIndices.X86Steps
import Proofs.ChaCha20.X86XorControl
import Proofs.Poly1305.X86MacFragments

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ChaCha20.X86_64 (below)
open Crypto.Poly1305.X86_64 (move loadWord move_effect load_word_effect)

private def maskCount : Instr := ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩
private def testCount : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 112#64), 4⟩
private def markByte : Instr := ⟨.mov .b bufferIndex (.imm (-128#64)), 5⟩
private def increase : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩

private theorem maskCount_effect (s : Cpu) (live : s.ms = none) :
    step maskCount s = {s.undefBit.2 with
      regs := s.regs.set .rcx (s.regs.get .rcx &&& 127#64),
      flags := Flags.logic .q (s.regs.get .rcx &&& 127#64) s.undefBit.1 s.flags, rip := s.rip + 4#64} := by
  simp [maskCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView_q, Value.trunc_q, Cpu.undefBit,
    Op.lockIllegal, Operand.locked]

private theorem testCount_effect (s : Cpu) (live : s.ms = none) :
    step testCount s = {s with flags := Flags.sub .q (s.regs.get .rcx) 112#64 s.flags, rip := s.rip + 4#64} := by
  unfold testCount
  rw [step_cmp_reg_imm _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

private theorem markByte_effect (s : Cpu) (live : s.ms = none) :
    step markByte s = {s with mem := s.mem.write (s.regs.get .r12 + s.regs.get .rcx) 128#8, rip := s.rip + 5#64} := by
  simp (config := {decide := true}) [markByte, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.readOperand, Cpu.writeMem, Cpu.setRip, bufferIndex,
    Mem.writeSize, Mem.writeN, Size.bytes, Size.mask, Value.trunc, Ea.addr, Ea.offset, Scale.toVal]

private theorem increase_effect (s : Cpu) (live : s.ms = none) :
    step increase s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx + 1#64),
      flags := Flags.inc .q (s.regs.get .rcx) s.flags, rip := s.rip + 3#64} := by
  unfold increase
  rw [step_inc_reg _ _ live]
  simp [Cpu.getReg, Value.writeView_q, Value.trunc_q, Flags.addResult]

structure MarkerView (s out : Cpu) (length : Val) : Prop where
  context : out.regs.get .rbx = s.regs.get .rdi
  buffer : out.regs.get .r12 = s.regs.get .rdi + 72#64
  output : out.regs.get .rbp = s.regs.get .rsi
  index : out.regs.get .rcx = (length &&& 127#64) + 1#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  cursor : out.rip = s.rip + 26#64
  live : out.ms = none
  memory : out.mem = s.mem.write (s.regs.get .rdi + 72#64 + (length &&& 127#64)) 128#8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mark_effect (s : Cpu) (length : Val) (live : s.ms = none)
    (bytes : s.mem.readSize .q (s.regs.get .rdi + 64#64) = length) :
    MarkerView s (run finalMarkerCode s) length := by
  let rb := step (move .rbx .rdi) s
  let rp := step (move .rbp .rsi) rb
  let arguments := step ⟨.lea .q .r12 {base := some .rbx, disp := 72#64}, 4⟩ rp
  let loaded := step (loadWord .rcx .rbx 64#64 4) arguments
  let count := step maskCount loaded
  have first := move_effect s .rbx .rdi live
  have second := move_effect rb .rbp .rsi (by rw [show rb = _ from first]; exact live)
  have alive : rp.ms = none := by rw [show rp = _ from second, show rb = _ from first]; exact live
  have begin :
      arguments.regs = ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12
        (s.regs.get .rdi + 72#64) ∧
      arguments.rip = s.rip + 10#64 ∧ arguments.mem = s.mem ∧ arguments.ms = none := by
    unfold arguments
    rw [step_lea _ _ _ alive, show rp = _ from second, show rb = _ from first]
    simp [Ea.offset, Value.writeView_q, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, live]
    rfl
  have context : arguments.regs.get .rbx = s.regs.get .rdi := by rw [begin.1]; simp [Regs.get_set_ne, Regs.get_set_same]
  have load : arguments.mem.readSize .q (arguments.regs.get .rbx + 64#64) = length := by
    rw [show arguments.regs.get .rbx = _ from context, show arguments.mem = _ from begin.2.2.1]
    exact bytes
  have middle : count.regs = arguments.regs.set .rcx (length &&& 127#64) ∧ count.rip = arguments.rip + 8#64 ∧
      count.mem = arguments.mem ∧ count.ms = none := by
    have read := load_word_effect arguments .rcx .rbx 64#64 4 begin.2.2.2
    have alive : loaded.ms = none := by rw [show loaded = _ from read]; exact begin.2.2.2
    rw [show count = _ from maskCount_effect loaded alive, show loaded = _ from read]
    simp [Regs.get_set_same, load, begin.2.2.2, BitVec.add_assoc, Cpu.undefBit]
  let marked := step markByte count
  let finish := step increase marked
  have last :
      finish.regs = count.regs.set .rcx (count.regs.get .rcx + 1#64) ∧
      finish.rip = count.rip + 8#64 ∧ finish.mem = count.mem.write (count.regs.get .r12 + count.regs.get .rcx) 128#8 ∧
      finish.ms = none := by
    have done := markByte_effect count middle.2.2.2
    have liveMarked : marked.ms = none := by rw [show marked = _ from done]; exact middle.2.2.2
    rw [show finish = _ from increase_effect marked liveMarked, show marked = _ from done]
    simp [BitVec.add_assoc, middle.2.2.2]
  have exactCode : run finalMarkerCode s = finish := rfl
  rw [exactCode]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, last.2.2.2, ?_⟩
  · rw [last.1, middle.1, begin.1]
    simp [Regs.get_set_ne, Regs.get_set_same]
  · rw [last.1, middle.1, begin.1]
    simp [Regs.get_set_ne, Regs.get_set_same]
  · rw [last.1, middle.1, begin.1]
    simp [Regs.get_set_ne, Regs.get_set_same]
  · rw [last.1, middle.1]
    simp [Regs.get_set_same]
  · rw [last.1, middle.1, begin.1]
    simp [Regs.get_set_ne]
  · rw [last.2.1, middle.2.1, begin.2.1]
    simp [BitVec.add_assoc]
  · rw [last.2.2.1, middle.1, middle.2.2.1, begin.1, begin.2.2.1]
    simp [Regs.get_set_ne, Regs.get_set_same]

structure PadBranchView (s out : Cpu) (length : Val) (shortCursor : Val := 50#64) : Prop where
  context : out.regs.get .rbx = s.regs.get .rbx
  buffer : out.regs.get .r12 = s.regs.get .r12
  output : out.regs.get .rbp = s.regs.get .rbp
  stack : out.regs.get .rsp = s.regs.get .rsp
  cursor : out.rip = s.rip + (if (length &&& 127#64).toNat < 112 then shortCursor else 14#64)
  live : out.ms = none
  memory : out.mem = s.mem

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem padBranch_effect_at (s : Cpu) (length displacement : Val) (live : s.ms = none)
    (bytes : s.mem.readSize .q (s.regs.get .rbx + 64#64) = length)
    (target : (length &&& 127#64).toNat < 112 → canonical (s.rip + (14#64 + displacement)) = true) :
    PadBranchView s (run (finalOnlyOneBlock.take 3 ++ [⟨.jcc .b displacement, 2⟩]) s) length (14#64 + displacement) := by
  let loaded := step (loadWord .rcx .rbx 64#64 4) s
  let masked := step maskCount loaded
  let tested := step testCount masked
  have testedState : tested.regs = s.regs.set .rcx (length &&& 127#64) ∧ tested.rip = s.rip + 12#64 ∧
      tested.mem = s.mem ∧ tested.ms = none ∧
      Cc.b.eval tested.flags = decide ((length &&& 127#64).toNat < 112) := by
    have read := load_word_effect s .rcx .rbx 64#64 4 live
    rw [bytes] at read
    have loadedLive : loaded.ms = none := by rw [show loaded = _ from read]; exact live
    have anded := maskCount_effect loaded loadedLive
    have maskedLive : masked.ms = none := by rw [show masked = _ from anded]; exact loadedLive
    rw [show tested = _ from testCount_effect masked maskedLive, show masked = _ from anded, show loaded = _ from read]
    simp [Regs.get_set_same, below, BitVec.add_assoc, live, Cpu.undefBit, Value.uval, Value.trunc_q]
  have runBranch : run (finalOnlyOneBlock.take 3 ++ [⟨.jcc .b displacement, 2⟩]) s = step ⟨.jcc .b displacement, 2⟩ tested := rfl
  rw [runBranch]
  have jump : tested.rip + 2#64 + displacement = s.rip + (14#64 + displacement) := by
    rw [testedState.2.1]
    bv_omega
  rw [step_jcc _ _ testedState.2.2.2.1 (fun possible => by
    rw [jump]
    exact target (by simpa [testedState.2.2.2.2] using possible))]
  by_cases short : (length &&& 127#64).toNat < 112 <;>
    constructor <;> simp [testedState.1, testedState.2.1, testedState.2.2.1, testedState.2.2.2.1,
      testedState.2.2.2.2, BitVec.toNat_and, short, Regs.get_set_ne, BitVec.add_assoc] <;>
    split <;> bv_omega

theorem padBranch_effect (s : Cpu) (length : Val) (live : s.ms = none)
    (bytes : s.mem.readSize .q (s.regs.get .rbx + 64#64) = length)
    (target : (length &&& 127#64).toNat < 112 → canonical (s.rip + 50#64) = true) :
    PadBranchView s (run finalOnlyOneBlock s) length :=
  padBranch_effect_at s length 36#64 live bytes target

end Crypto.SHA512OneShot.X86_64
