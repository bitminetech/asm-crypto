import Proofs.X25519.X86CoordinateEntry
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect saveWord)

def pointWords : List (Val × Val) :=
  [(160, 1), (168, 0), (176, 0), (184, 0), (64, 1), (72, 0), (80, 0), (88, 0),
    (96, 0), (104, 0), (112, 0), (120, 0)]

def pointMemory (s : Cpu) : Mem :=
  pointWords.foldl (fun m (off, value) => m.writeSize .q (s.regs.get .rsp + off) value) s.mem

private theorem xor_clear (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    let out := step ⟨.bin .xor .d (.reg r) (.reg r), len⟩ s
    out.regs = s.regs.set r 0 ∧ out.mem = s.mem ∧
      out.rip = s.rip + BitVec.ofNat 64 len ∧ out.ms = none := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Value.trunc, Size.mask]

structure PointEntry (s out : Cpu) : Prop where
  memory : out.mem = pointMemory s
  registers : out.regs = ((s.regs.set .rax 0).set .r13 0).set .r12 254
  pc : out.rip = s.rip + 91#64
  live : out.ms = none

private def storePoints : List Instr :=
  [initOne 160 12, saveWord .rsp 168 .rax 8, saveWord .rsp 176 .rax 8, saveWord .rsp 184 .rax 8,
   initOne 64 9, saveWord .rsp 72 .rax 5, saveWord .rsp 80 .rax 5, saveWord .rsp 88 .rax 5,
   saveWord .rsp 96 .rax 5, saveWord .rsp 104 .rax 5, saveWord .rsp 112 .rax 5, saveWord .rsp 120 .rax 5]

private theorem initOne_store (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    step (initOne off len) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp + off) 1, rip := s.rip + BitVec.ofNat 64 len} := by
  change step (storeImmediate .rsp off 1 len) s = _
  rw [store_immediate_effect _ _ _ _ _ live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem stores (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0) :
    let out := execute storePoints s
    out.regs = s.regs ∧ out.mem = pointMemory s ∧ out.rip = s.rip + 80#64 ∧ out.ms = none := by
  simp only [storePoints, execute, List.foldl_cons, List.foldl_nil, initOne_store, store_qword, live,
    pointMemory, pointWords, zero, BitVec.add_assoc]
  exact ⟨trivial, trivial, rfl, trivial⟩

theorem point_entry (s : Cpu) (live : s.ms = none) :
    PointEntry s (execute initializePoints s) := by
  let zero := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
  let stored := execute storePoints zero
  let clear := step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ stored
  let out := step ⟨.mov .d (.reg .r12) (.imm 254), 6⟩ clear
  obtain ⟨zr, zm, zp, zl⟩ := xor_clear s .rax 2 live
  have atZero : zero.regs.get .rax = 0 := by
    change zero.regs = _ at zr
    rw [zr, Regs.get_set_same]
  obtain ⟨sr, sm, sp, sl⟩ := stores zero zl atZero
  obtain ⟨cr, cm, cp, cl⟩ := xor_clear stored .r13 3 sl
  have final : out = {clear with regs := clear.regs.set .r12 254, rip := clear.rip + 6} := by
    dsimp only [out]
    rw [step_mov_reg_imm _ _ _ cl]
    rfl
  change PointEntry s out
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [final, show clear.mem = stored.mem from cm, show stored.mem = pointMemory zero from sm]
    have stack : zero.regs.get .rsp = s.regs.get .rsp := by rw [zr, Regs.get_set_ne _ _ _ _ (by decide)]
    unfold pointMemory
    rw [stack, zm]
  · rw [final, cr, sr, zr]
  · rw [final, cp, sp, zp]
    simp only [BitVec.add_assoc]
    rfl
  · exact final ▸ cl

end Crypto.X25519.Ladder.X86_64
