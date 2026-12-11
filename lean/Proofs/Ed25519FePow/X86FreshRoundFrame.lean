import Proofs.Ed25519FePow.X86FreshLoopControl

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X25519.Invert.X86_64 (countMove count_effect select_limb_effect shiftByCL testLowBit shift_data test_data)
open Crypto.X86_64 (platformState savedReg)
open Crypto.X25519.Mul.X86_64 (nthWord writes_byteView)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.X86_64 (byteView_read byteView_read64)

structure ProbeFrame (s t : Cpu) : Prop where
  regs : ∀ g : GPR, g ≠ .rax → g ≠ .rcx → t.regs.get g = s.regs.get g
  machine : platformState t = platformState s

private theorem ProbeFrame.trans {s t u : Cpu} (a : ProbeFrame s t) (b : ProbeFrame t u) : ProbeFrame s u :=
  ⟨fun g h k => (b.regs g h k).trans (a.regs g h k), b.machine.trans a.machine⟩

private theorem moveFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step (move .rax .r12) s) := by
  rw [move_effect s .rax .r12 live]
  exact ⟨fun _ no _ => Regs.get_set_ne _ _ _ _ (Ne.symm no), rfl⟩

private theorem selectFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step powerLimbSelect s) := by
  constructor
  · intro r keep _
    simp (config := {decide := true}) [powerLimbSelect, X86.step, Cpu.stopped, live, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, Regs.get_set_ne, Ne.symm keep]
  · simp (config := {decide := true}) [powerLimbSelect, X86.step, Cpu.stopped, live, Flags.shiftCount,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Value.trunc_q, Value.writeView_q, platformState]
    rfl

private theorem loadFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step powerLimbLoad s) := by
  rw [powerLimbLoad_effect s live]
  exact ⟨fun _ no _ => Regs.get_set_ne _ _ _ _ (Ne.symm no), rfl⟩

private theorem indexFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step countMove s) := by
  rw [countMove, step_mov_reg_reg _ _ _ live]
  exact ⟨fun _ _ no => Regs.get_set_ne _ _ _ _ (Ne.symm no), rfl⟩

private theorem shiftFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step shiftByCL s) := by
  have plain : ∀ r : GPR, r ≠ .rax → (step shiftByCL s).regs.get r = s.regs.get r := by
    intro r keep
    by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
      simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
        Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Value.writeView_q,
        Regs.get_set_ne, Ne.symm keep]
  refine ⟨fun r keep _ => plain r keep, ?_⟩
  by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0 <;>
    simp [shiftByCL, X86.step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.writeOperand,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, platformState] <;> rfl

private theorem testFrame (s : Cpu) (live : s.ms = none) : ProbeFrame s (step testLowBit s) := by
  constructor
  · intro r _ _
    simp [testLowBit, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
  · simp [testLowBit, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, platformState]
    rfl

theorem probe_frame (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 42#64) = true)
    (loadPC : (execute powerProbeLoad s).rip = s.rip + 15#64) : ProbeFrame s (powerProbe s) := by
  let a := step (move .rax .r12) s
  let b := step powerLimbSelect a
  let d := step powerLimbLoad b
  let load := step countMove d
  let shifted := step shiftByCL load
  let tested := step testLowBit shifted
  have alive : a.ms = none := (congrArg Cpu.ms (move_effect s .rax .r12 live)).trans live
  have blive : b.ms = none := (select_limb_effect a alive).2.2.2.2
  have dlive : d.ms = none := (congrArg Cpu.ms (powerLimbLoad_effect b blive)).trans blive
  have llive : load.ms = none := by
    change (step countMove d).ms = none
    rw [countMove, step_mov_reg_reg _ _ _ dlive]
    exact dlive
  obtain ⟨_, spc, slive, _⟩ := shift_data load llive
  obtain ⟨_, tpc, tlive, _⟩ := test_data shifted slive
  have jumpPC : canonical (tested.rip + 2#64 + 20#64) = true := by
    rw [show tested.rip = shifted.rip + 2#64 from tpc, show shifted.rip = load.rip + 3#64 from spc,
      show load.rip = _ from loadPC]
    simp only [BitVec.add_assoc]
    exact target
  have branch : ProbeFrame tested (step powerSkip tested) := by
    rw [powerSkip, step_jcc _ _ tlive (fun _ => jumpPC)]
    split <;> exact ⟨fun _ _ _ => rfl, rfl⟩
  exact (moveFrame s live).trans ((selectFrame a alive).trans ((loadFrame b blive).trans
    ((indexFrame d dlive).trans ((shiftFrame load llive).trans ((testFrame shifted slive).trans branch)))))

theorem squareCopy_result (s : Cpu) (live : s.ms = none) :
    fieldAt (squareCopy s) (s.regs.get .rsp + 32#64) = fieldAt s (s.regs.get .rsp + 64#64) := by
  have stored := (squareCopy_effect s live).1
  let w := memoryWords s (s.regs.get .rsp + 64#64)
  have each (i : Fin 4) : (squareCopy s).mem.readSize .q
      (s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [byteView_read64, stored, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have h0 := each 0
  have h1 := each 1
  have h2 := each 2
  have h3 := each 3
  change (memoryWords (squareCopy s) (s.regs.get .rsp + 32#64)).bytes = w.bytes
  generalize w = words at h0 h1 h2 h3 ⊢
  cases words
  simp [memoryWords, nthWord, BitVec.add_assoc] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

theorem squareCopy_outside (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 32 ≤ (p - (s.regs.get .rsp + 32#64)).toNat) :
    (squareCopy s).mem.read p = s.mem.read p := by
  rw [← byteView_read (squareCopy s).mem, (squareCopy_effect s live).1, writes_byteView]
  rw [read8_of_cell p (writeWords_outside _ _ _ 4 p outside), byteView_read]

end Crypto.Ed25519.FePow.X86_64
