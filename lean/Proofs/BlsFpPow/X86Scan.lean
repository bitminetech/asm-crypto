import Proofs.BlsFpPow.X86Exponent

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants execute_append move move_effect)
open Crypto.Kzg.FrInverse.X86_64 (tableLoad load_effect)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.X86_64.FieldReplay (loaded)

private theorem select_keeps (s : Cpu) (reg : GPR) (elsewhere : GPR.rcx ≠ reg) (live : s.ms = none) :
    (step selectLimb s).regs.get reg = s.regs.get reg := by
  simp [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne _ _ _ _ elsewhere]

private theorem scale_keeps (s : Cpu) (reg : GPR) (elsewhere : GPR.rcx ≠ reg) (live : s.ms = none) :
    (step scaleIndex s).regs.get reg = s.regs.get reg ∧ (step scaleIndex s).ms = none := by
  simp [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne _ _ _ _ elsewhere]

private theorem shift_keeps (s : Cpu) (reg : GPR) (elsewhere : GPR.rax ≠ reg) (live : s.ms = none) :
    (step shiftByCL s).regs.get reg = s.regs.get reg := by
  simp [shiftByCL, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne _ _ _ _ elsewhere]
  split <;> simp [Regs.get_set_ne _ _ _ _ elsewhere]

private theorem seal_keeps (s : Cpu) (reg : GPR) (elsewhere : GPR.rax ≠ reg) (live : s.ms = none) :
    (step sealDigit s).regs.get reg = s.regs.get reg := by
  simp [sealDigit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc, Value.writeView, Size.mask, Regs.get_set_ne _ _ _ _ elsewhere]

private theorem prefix_keeps (s : Cpu) (reg : GPR) (cr : GPR.rcx ≠ reg) (ar : GPR.rax ≠ reg)
    (live : s.ms = none) : (execute exponentPrefix s).regs.get reg = s.regs.get reg := by
  let moved := step (move .rcx .r12) s
  let limited := step selectLimb moved
  let loaded := step tableLoad limited
  have copy := move_effect s .rcx .r12 live
  have next : moved.ms = none := (congrArg Cpu.ms copy).trans live
  have limitedLive : limited.ms = none := (select_limb_effect moved next).2.2.2.2.2
  have loadedWord := load_effect limited limitedLive
  have loadedLive : loaded.ms = none := (congrArg Cpu.ms loadedWord).trans limitedLive
  change (step (move .rcx .r12) loaded).regs.get reg = _
  rw [move_effect _ _ _ loadedLive, Regs.get_set_ne _ _ _ _ cr]
  change (step tableLoad limited).regs.get reg = _
  rw [loadedWord, Regs.get_set_ne _ _ _ _ ar]
  rw [show limited.regs.get reg = moved.regs.get reg from select_keeps moved reg cr next]
  change (step (move .rcx .r12) s).regs.get reg = _
  rw [copy, Regs.get_set_ne _ _ _ _ cr]

theorem DigitSite.keeps (site : DigitSite) (s : Cpu) (reg : GPR) (cr : GPR.rcx ≠ reg) (ar : GPR.rax ≠ reg)
    (e : Nat) (i : Fin 96) (live : s.ms = none) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (literal : s.mem.readSize .q (tableAddress s i.val) = exponentWord e (i.val / 16))
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    (site.result s).regs.get reg = s.regs.get reg := by
  let start := execute exponentPrefix s
  let scaled := step scaleIndex start
  let shifted := step shiftByCL scaled
  let examineResult := execute examine s
  obtain ⟨_, _, pc, _, ready⟩ := examine_effect s e i live index literal
  have startLive : start.ms = none := (exponent_prefix s i live index).2.2.2.1
  have scaledLive : scaled.ms = none := (scale_keeps start reg cr startLive).2
  have shiftedLive : shifted.ms = none := (shift_data scaled scaledLive).2.2.1
  have taken : canonical (examineResult.rip + 2#64 + site.displacement) = true := by
    change (execute examine s).rip = _ at pc
    rw [show examineResult.rip = _ from pc, BitVec.add_assoc s.rip]
    exact target
  unfold DigitSite.result DigitSite.branch
  rw [step_jcc _ _ ready (fun _ => taken)]
  have kept := (seal_keeps shifted reg ar shiftedLive).trans
    ((shift_keeps scaled reg ar scaledLive).trans ((scale_keeps start reg cr startLive).1.trans
      (prefix_keeps s reg cr ar live)))
  cases site <;> split <;> exact kept

theorem DigitSite.follow_frame (site : DigitSite) {base : Val} (c : Invocation base) {s : Cpu}
    (frame : TableFrame c s) (i : Fin 96) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    TableFrame c (site.result s) ∧ (site.result s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨literal, _⟩ := exponent_available c frame i
  have effect := examine_branch site s c.exponentWords.value i frame.active index literal target
  have kept (reg : GPR) (cr : GPR.rcx ≠ reg) (ar : GPR.rax ≠ reg) :=
    site.keeps s reg cr ar c.exponentWords.value i frame.active index literal target
  refine ⟨⟨(kept .rsp (by decide) (by decide)).trans frame.stack, effect.2.2.1,
    (kept .rbx (by decide) (by decide)).trans frame.output,
    (kept .rbp (by decide) (by decide)).trans frame.exponent, ?_, ?_⟩, kept .r12 (by decide) (by decide)⟩
  · change OutsideFrame c.cpu (step site.branch (execute examine s)).mem
    rw [effect.2.1]
    exact frame.external
  · change SavedIntact c.cpu (step site.branch (execute examine s)).mem
    rw [effect.2.1]
    exact frame.saved

set_option maxRecDepth 16000 in
theorem latch_sites (site : LatchSite) : checkedFragment site.offset site.code = true := by
  cases site <;> decide +kernel

theorem LatchSite.grants (site : LatchSite) (a : Authority) (s : Cpu) : DataGrants a site.code s := by
  cases site <;> exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem LatchSite.follow_frame (site : LatchSite) {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 96)
    (frame : TableFrame c s) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (target : canonical (s.rip + 6#64 + site.displacement) = true) :
    TableFrame c (execute site.code s) := by
  have result := latch_effect site s i frame.active index target
  refine ⟨(result.other .rsp (by decide)).trans frame.stack, result.live,
    (result.other .rbx (by decide)).trans frame.output, (result.other .rbp (by decide)).trans frame.exponent, ?_, ?_⟩
  · rw [result.memory]
    exact frame.external
  · rw [result.memory]
    exact frame.saved

end Crypto.BlsFpPow.X86_64
