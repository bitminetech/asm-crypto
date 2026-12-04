import Proofs.X25519.X86Loop

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.X25519Cswap (maskWord)

def finalMask : List Instr := [copyMask, negateMask]

set_option maxRecDepth 16384 in
theorem final_mask_bytes :
    decodeAt 809 = some copyMask ∧ decodeAt 812 = some negateMask := by decide +kernel

theorem final_mask (s : Cpu) (live : s.ms = none) (last : Bool)
    (previous : s.regs.get .r13 = BitVec.ofNat 64 last.toNat) :
    let out := execute finalMask s
    out.regs = s.regs.set .rbx (maskWord last) ∧ out.rip = s.rip + 6#64 ∧
      out.mem = s.mem ∧ out.ms = none := by
  let mid := step copyMask s
  have full (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes
  have move : mid = {s with regs := s.regs.set .rbx (s.regs.get .r13), rip := s.rip + 3} := by
    dsimp only [mid]
    simp (config := {decide := true}) [copyMask, step_mov, live, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Value.trunc, full]
  change (step negateMask mid).regs = _ ∧ (step negateMask mid).rip = _ ∧
    (step negateMask mid).mem = _ ∧ (step negateMask mid).ms = _
  rw [move]
  simp (config := {decide := true}) [negateMask, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.trunc, Value.writeView, Flags.subResult, Regs.get_set_same, Regs.set_set_same,
    BitVec.add_assoc, previous]
  cases last <;> rfl

theorem run_final_swaps {base : Val} {authority : Authority} {s : Cpu}
    (last : Bool) (pc : s.rip = base + 809#64) (ready : WorkReady base authority s)
    (prev : s.regs.get .r13 = BitVec.ofNat 64 last.toNat) :
    ∃ out, SwapPair base authority 20 21 last (execute finalMask s) out ∧
      fieldImage out = (fieldImage s).swap last ∧ out.rip = base + 857#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbp = s.regs.get .rbp := by
  let mid := execute finalMask s
  obtain ⟨regs, atMask, memory, awake⟩ := final_mask s ready.live last prev
  have sp : mid.regs.get .rsp = s.regs.get .rsp := by
    change mid.regs = _ at regs
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
  have start : mid.rip = base + BitVec.ofNat 64 (prepareOffset 20) := by
    rw [show mid.rip = _ from atMask, pc, BitVec.add_assoc]
    rfl
  have mask : mid.regs.get .rbx = maskWord last := by rw [regs, Regs.get_set_same]
  obtain ⟨out, pair⟩ := swap_pair 20 21 last rfl rfl rfl start
    (ready.same_state (show mid.mem = _ from memory) sp awake) mask
  refine ⟨out, pair, ?_, ?_, pair.sp.trans sp, ?_⟩
  · rw [pair.values]
    unfold fieldImage
    rw [show mid.mem = _ from memory, sp]
  · rw [pair.pc, BitVec.add_assoc]
    rfl
  · have dest : mid.regs.get .rbp = s.regs.get .rbp := by rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    exact (pair.saved 1).trans dest

end Crypto.X25519.Ladder.X86_64
