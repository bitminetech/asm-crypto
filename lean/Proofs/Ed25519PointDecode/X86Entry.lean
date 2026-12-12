import Proofs.Ed25519PointDecode.X86Guard
import Proofs.Ed25519Freeze.X86Arithmetic
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller callerStack caller_enter_execution)
open Crypto.Ed25519.Freeze.X86_64 (copy shr63 btr63)
open Crypto.Ed25519.Freeze (clearTop)

def saveFrame : List Instr := callerEnter 360#64 7

def loadInput (r : GPR) (offset : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg r) (.mem {base := some .rdi, disp := offset}), len⟩

def storeOrdinate (r : GPR) (offset : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := offset}) (.reg r), len⟩

def readInput : List Instr :=
  [copy .rbx .rsi, loadInput .r8 0 3, loadInput .r9 8 4, loadInput .r10 16 4, loadInput .r11 24 4]

def separateSign : List Instr := [copy .rbp .r11, shr63 .rbp, btr63 .r11]

def writeOrdinate : List Instr :=
  [storeOrdinate .r8 0 4, storeOrdinate .r9 8 5, storeOrdinate .r10 16 5, storeOrdinate .r11 24 5]

set_option maxRecDepth 8192 in
theorem entry_decodes :
    (instructions.take 19).mapM decode = some (saveFrame ++ readInput ++ separateSign ++ writeOrdinate) := by
  decide +kernel

theorem readInput_effect (s : Cpu) (live : s.ms = none) :
    let t := run readInput s
    t.rip = s.rip + 18#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rsi ∧ t.regs.get .r8 = s.mem.readSize .q (s.regs.get .rdi) ∧
    t.regs.get .r9 = s.mem.readSize .q (s.regs.get .rdi + 8#64) ∧
    t.regs.get .r10 = s.mem.readSize .q (s.regs.get .rdi + 16#64) ∧
    t.regs.get .r11 = s.mem.readSize .q (s.regs.get .rdi + 24#64) ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp only [readInput, copy, loadInput, run, List.foldl_cons, List.foldl_nil, step_mov_reg_reg,
    step_mov_reg_mem, Live, live, Cpu.getReg, Value.trunc_q, Value.writeView_q, Regs.get_set_same,
    Regs.get_set_ne, Ea.addr, Ea.offset, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Bool.false_eq_true, if_false, true_and, ne_eq, reduceCtorEq, not_false_eq_true]

theorem resetTop (s : Cpu) (live : s.ms = none) :
    step (btr63 .r11) s =
      let original := s.regs.get .r11
      let (pf, p) := s.undefBit
      let (af, a) := p.undefBit
      let (sf, n) := a.undefBit
      let (ofl, o) := n.undefBit
      let changed := o.setFlags { o.flags with cf := original.getLsbD 63, pf := pf, af := af, sf := sf, of := ofl }
      (changed.setReg .q .r11 (clearTop original)).setRip (s.rip + 5) := by
  have noMask (w : Val) : w &&& 18446744073709551615#64 = w := by bv_kernel
  simp (config := {decide := true}) [btr63, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.trunc,
    clearTop, Size.mask, noMask]

set_option maxHeartbeats 300000 in
theorem separateSign_effect (s : Cpu) (live : s.ms = none) :
    let t := run separateSign s
    t.rip = s.rip + 12#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .r8 = s.regs.get .r8 ∧
    t.regs.get .r9 = s.regs.get .r9 ∧ t.regs.get .r10 = s.regs.get .r10 ∧
    t.regs.get .r11 = clearTop (s.regs.get .r11) ∧
    t.regs.get .rbp = s.regs.get .r11 >>> 63 ∧ t.mem = s.mem ∧ t.ms = none := by
  have shiftCount : Flags.shiftCount .q 63 = 63 := by decide +kernel
  have count : Flags.shiftCount .q 63 ≠ 0 := by decide +kernel
  simp only [separateSign, copy, shr63, run, List.foldl_cons, List.foldl_nil, step_mov_reg_reg,
    step_shift_reg_nonzero _ _ _ _ _ count, shiftCount, resetTop, Live, live, Cpu.undefBit, Cpu.setFlags,
    Cpu.setReg, Cpu.setRip, Cpu.getReg, Value.trunc_q, Value.writeView_q, Regs.get_set_same,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd, Bool.false_eq_true, if_false, true_and, ne_eq, reduceCtorEq, not_false_eq_true]

theorem writeOrdinate_effect (s : Cpu) (live : s.ms = none) :
    let t := run writeOrdinate s
    let sp := s.regs.get .rsp
    t.rip = s.rip + 19#64 ∧ t.regs = s.regs ∧ t.ms = none ∧
      t.mem = (((s.mem.writeSize .q sp (s.regs.get .r8)).writeSize
        .q (sp + 8#64) (s.regs.get .r9)).writeSize .q (sp + 16#64) (s.regs.get .r10)).writeSize
        .q (sp + 24#64) (s.regs.get .r11) := by
  simp only [writeOrdinate, storeOrdinate, run, List.foldl_cons, List.foldl_nil, step_mov_mem_reg,
    Live, live, Cpu.getReg, Value.trunc_q, Ea.addr, Ea.offset, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Bool.false_eq_true, if_false, true_and]

def preparedInput (s : Cpu) : Cpu :=
  run writeOrdinate (run separateSign (run readInput s))

theorem preparedInput_range (s : Cpu) (live : s.ms = none)
    (pass : canonical (s.rip + 79#64) = true)
    (fail : canonical (s.rip + 1014#64) = true) :
    let a := s.mem.readSize .q (s.regs.get .rdi)
    let b := s.mem.readSize .q (s.regs.get .rdi + 8#64)
    let c := s.mem.readSize .q (s.regs.get .rdi + 16#64)
    let d := s.mem.readSize .q (s.regs.get .rdi + 24#64)
    let value := assemble a.toNat b.toNat c.toNat d.toNat
    let t := preparedInput s
    (t.regs.get .rbp).toNat = value / 2 ^ 255 ∧
    (runRange t).rip = s.rip + (if PointEncode.prime ≤ value % 2 ^ 255 then 1014#64 else 79#64) ∧
    (runRange t).mem = t.mem ∧ (runRange t).ms = none ∧
    (runRange t).regs.get .rsp = s.regs.get .rsp := by
  obtain ⟨pcRead, _, _, aRead, bRead, cRead, dRead, _, readLive⟩ := readInput_effect s live
  obtain ⟨pcSign, _, _, aSign, bSign, cSign, dSign, sign, _, signLive⟩ := separateSign_effect _ readLive
  obtain ⟨pcWrite, regs, writeLive, _⟩ := writeOrdinate_effect _ signLive
  have clear (w : Val) : clearTop w = (w <<< 1) >>> 1 := by unfold clearTop; bv_kernel
  have top (w : Val) : (clearTop w).toNat < 2 ^ 63 := by
    rw [clear, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    have bound := w.isLt
    omega
  have pc : (preparedInput s).rip = s.rip + 49#64 := by
    unfold preparedInput
    rw [pcWrite, pcSign, pcRead]
    bv_omega
  have passAt : canonical ((preparedInput s).rip + 30#64) = true := by
    simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using pass
  have failAt : canonical ((preparedInput s).rip + 965#64) = true := by
    simpa only [pc, BitVec.add_assoc, BitVec.reduceAdd] using fail
  have masked : ((preparedInput s).regs.get .r11).toNat < 2 ^ 63 := by
    unfold preparedInput
    rw [regs, dSign, dRead]
    exact top _
  obtain ⟨edge, mem, edgeLive, stack⟩ := runRange_effect (preparedInput s) writeLive passAt failAt masked
  dsimp only
  refine ⟨?_, ?_, mem, edgeLive, ?_⟩
  · unfold preparedInput
    rw [regs, sign, dRead]
    exact (split_top _ _ _ _).1.symm
  · rw [edge, pc]
    simp only [preparedInput, regs, aSign, bSign, cSign, dSign, aRead, bRead, cRead, dRead, clear,
      ← (split_top _ _ _ _).2]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [stack]
    unfold preparedInput
    rw [regs, (separateSign_effect _ readLive).2.1, (readInput_effect _ live).2.1]

end Crypto.Ed25519.PointDecode.X86_64
