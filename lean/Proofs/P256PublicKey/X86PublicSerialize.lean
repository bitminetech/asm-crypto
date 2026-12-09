import Proofs.P256PublicKey.X86PublicSetup

namespace Crypto.P256.PublicKey.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem coordinate_source_public (off : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (coordinateSource off) s = parentTrace (coordinateSource off) t := by
  simp [coordinateSource, parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, load_word_effect, liveS, liveT,
    loadWord, fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc, pc, sp]
  simp [step, Cpu.stopped, liveS, liveT, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setRip, Regs.get_set_ne, BitVec.add_assoc, pc, sp]

theorem coordinate_word_public (reg : GPR) (off : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (coordinateWord reg off) s = parentTrace (coordinateWord reg off) t := by
  simp [coordinateWord, parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, step, Cpu.stopped,
    liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Regs.get_set_ne, BitVec.add_assoc, pc, dst]

def outputWords : List (GPR × Nat) → List Instr
  | [] => []
  | (reg, off) :: rest => coordinateWord reg off ++ outputWords rest

theorem output_words_public (words : List (GPR × Nat)) {s t : Cpu} (pc : s.rip = t.rip)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (outputWords words) s = parentTrace (outputWords words) t := by
  induction words generalizing s t with
  | nil => rfl
  | cons word tail ih =>
    obtain ⟨reg, off⟩ := word
    have a := coordinate_word_effect s reg off liveS
    have b := coordinate_word_effect t reg off liveT
    have nextPC : (execute (coordinateWord reg off) s).rip = (execute (coordinateWord reg off) t).rip := by rw [a, b, pc]
    have nextDst : (execute (coordinateWord reg off) s).regs.get .rbp = (execute (coordinateWord reg off) t).regs.get .rbp := by
      rw [a, b]; simp [Regs.get_set_ne, dst]
    have nextS : (execute (coordinateWord reg off) s).ms = none := by rw [a]; exact liveS
    have nextT : (execute (coordinateWord reg off) t).ms = none := by rw [b]; exact liveT
    simp only [outputWords, trace_append]
    rw [coordinate_word_public reg off pc dst liveS liveT, ih nextPC nextDst nextS nextT]

theorem coordinate_output_public (off : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (dst : s.regs.get .rbp = t.regs.get .rbp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (coordinateOutput off) s = parentTrace (coordinateOutput off) t := by
  have shape : coordinateOutput off = outputWords [(.r11, off), (.r10, off + 8), (.r9, off + 16), (.r8, off + 24)] := by
    simp [coordinateOutput, outputWords, List.append_assoc]
  rw [shape]
  exact output_words_public _ pc dst liveS liveT

structure SerializePair (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rbp = t.regs.get .rbp
  left : s.ms = none
  right : t.ms = none

theorem SerializePair.after_tag {s t : Cpu} (same : SerializePair s t) :
    SerializePair (tagged s) (tagged t) := by
  unfold tagged
  rw [tag_effect s same.left, tag_effect t same.right]
  exact ⟨congrArg (· + 4#64) same.pc, same.stack, same.output, same.left, same.right⟩

theorem SerializePair.after_load (off : Nat) {s t : Cpu} (same : SerializePair s t) :
    SerializePair (execute (coordinateSource off) s) (execute (coordinateSource off) t) := by
  have a := coordinate_loaded s off same.left
  have b := coordinate_loaded t off same.right
  exact ⟨a.pc.trans ((congrArg (· + 32#64) same.pc).trans b.pc.symm),
    a.stack.trans (same.stack.trans b.stack.symm), a.output.trans (same.output.trans b.output.symm),
    a.live.trans same.left, b.live.trans same.right⟩

theorem SerializePair.after_output (off : Nat) {s t : Cpu} (same : SerializePair s t) :
    SerializePair (execute (coordinateOutput off) s) (execute (coordinateOutput off) t) := by
  have a := coordinate_emitted s off same.left
  have b := coordinate_emitted t off same.right
  exact ⟨a.pc.trans ((congrArg (· + 40#64) same.pc).trans b.pc.symm),
    a.stack.trans (same.stack.trans b.stack.symm), a.output.trans (same.output.trans b.output.symm),
    a.live.trans same.left, b.live.trans same.right⟩

theorem serialize_public {s t : Cpu} (same : SerializePair s t) :
    parentTrace serializeCode s = parentTrace serializeCode t := by
  have tag := same.after_tag
  have lx := tag.after_load 224
  have ex := lx.after_output 1
  have ly := ex.after_load 256
  have ey := ly.after_output 33
  simp only [serializeCode, trace_append, Crypto.Poly1305.X86_64.execute_append]
  change parentTrace [tagInstruction] s ++ parentTrace (coordinateSource 224) (tagged s) ++
    parentTrace (coordinateOutput 1) (loadedX s) ++ parentTrace (coordinateSource 256) (emittedX s) ++
    parentTrace (coordinateOutput 33) (loadedY s) ++
    parentTrace [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] (emittedY s) =
    parentTrace [tagInstruction] t ++ parentTrace (coordinateSource 224) (tagged t) ++
    parentTrace (coordinateOutput 1) (loadedX t) ++ parentTrace (coordinateSource 256) (emittedX t) ++
    parentTrace (coordinateOutput 33) (loadedY t) ++
    parentTrace [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] (emittedY t)
  have tagTrace : parentTrace [tagInstruction] s = parentTrace [tagInstruction] t := by
    simp [parentTrace, observes, tagInstruction, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, same.pc, same.output]
  have finishTrace : parentTrace [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] (emittedY s) =
      parentTrace [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] (emittedY t) := by
    have endPC : (emittedY s).rip = (emittedY t).rip := ey.pc
    simp [parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, endPC]
  simp only [loadedX, emittedX, loadedY, emittedY] at *
  rw [tagTrace, coordinate_source_public 224 tag.pc tag.stack tag.left tag.right,
    coordinate_output_public 1 lx.pc lx.output lx.left lx.right,
    coordinate_source_public 256 ex.pc ex.stack ex.left ex.right,
    coordinate_output_public 33 ly.pc ly.output ly.left ly.right, finishTrace]

end Crypto.P256.PublicKey.X86_64
