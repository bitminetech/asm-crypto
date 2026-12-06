import Proofs.KzgBlobToPoly.X86Enter
import Proofs.KzgBlobToPoly.X86Fragments
import Proofs.KzgBlobToPoly.X86Control

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def argumentTail : List Instr :=
  [⟨.lea .q .rdi {base := some .rbx, index := some .rsi}, 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩]

def moved (s : Cpu) := step (move .rsi .r13) s

def scaled (s : Cpu) := step scaleIndex (moved s)

def arguments (s : Cpu) := execute operands s

def argumentEvents (s : Cpu) : List Event :=
  (wrapperEvents [move .rsi .r13] s ++ [((moved s).rip, scaleIndex, [])]) ++
    wrapperEvents argumentTail (scaled s)

theorem scale_fields (s : Cpu) (live : s.ms = none) :
    let t := step scaleIndex s
    t.regs = s.regs.set .rsi (s.regs.get .rsi <<< 5) ∧ t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Op.lockIllegal,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Flags.shiftCount, Value.writeView, Value.trunc_q]

theorem arguments_fields (s : Cpu) (live : s.ms = none) :
    let out := arguments s
    let offset := s.regs.get .r13 <<< 5
    out.regs = ((s.regs.set .rsi offset).set .rdi (s.regs.get .rbx + offset)).set .rsi (offset + s.regs.get .rbp) ∧
      out.rip = s.rip + 14#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  have prefixEq := move_effect s .rsi .r13 live
  have start : (moved s).ms = none := by unfold moved; rw [prefixEq]; exact live
  obtain ⟨scaledRegs, scaledPC, scaledMem, scaledLive⟩ := scale_fields (moved s) start
  let b := step ⟨.lea .q .rdi {base := some .rbx, index := some .rsi}, 4⟩ (scaled s)
  have lea : b =
      {scaled s with
       regs := (scaled s).regs.set .rdi ((scaled s).regs.get .rbx + (scaled s).regs.get .rsi)
       rip := (scaled s).rip + 4#64} := by
    unfold b
    rw [step_lea _ _ _ (by exact scaledLive) rfl]
    simp [Cpu.getReg, Ea.offset, Scale.toVal, Value.writeView_q, Value.trunc_q]
  have endLive : b.ms = none := by rw [lea]; exact scaledLive
  change let out := step ⟨.bin .add .q (.reg .rsi) (.reg .rbp), 3⟩ b
    let offset := s.regs.get .r13 <<< 5
    out.regs = ((s.regs.set .rsi offset).set .rdi (s.regs.get .rbx + offset)).set .rsi (offset + s.regs.get .rbp) ∧
      out.rip = s.rip + 14#64 ∧ out.mem = s.mem ∧ out.ms = none
  rw [step_add_reg_reg .q .rsi .rbp endLive]
  change (scaled s).regs = _ at scaledRegs
  change (scaled s).rip = _ at scaledPC
  change (scaled s).mem = _ at scaledMem
  simp only [lea, Cpu.getReg, Value.writeView_q, Value.trunc_q, scaledRegs, scaledPC, scaledMem, moved,
    prefixEq, Regs.get_set_ne _ _ _ _ (by decide : .rdi ≠ .rbp),
    Regs.get_set_ne _ _ _ _ (by decide : .rdi ≠ .rsi), Regs.get_set_ne _ _ _ _ (by decide : .rsi ≠ .rbx),
    Regs.get_set_ne _ _ _ _ (by decide : .rsi ≠ .rbp), Regs.get_set_same, Regs.set_set_same, BitVec.add_assoc]
  have active : (scaled s).ms = none := scaledLive
  rw [active]
  simp [Flags.addResult, Value.trunc_q]

theorem arguments_path {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 31#64) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base auth) :
    LinkedReplay (family base) auth s (argumentEvents s) (arguments s) := by
  have start := move_effect s .rsi .r13 live
  have movedLive : (moved s).ms = none := by unfold moved; rw [start]; exact live
  have first :=  wrapper_fragment (ops := [move .rsi .r13]) (by decide +kernel) image rights pc movedLive
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  have movedPC : (moved s).rip = base + 34#64 := by
    unfold moved
    rw [start]
    change s.rip + 3#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have step := scale_step (first.keeps_code rights image) rights movedPC movedLive
  have combined := first.append step
  have scaledPC : (scaled s).rip = base + 38#64 := by
    change (X86.step scaleIndex (moved s)).rip = _
    rw [(scale_fields (moved s) movedLive).2.1, movedPC, BitVec.add_assoc]
    rfl
  have shape : execute argumentTail (scaled s) = arguments s := rfl
  have tail := wrapper_fragment (ops := argumentTail) (by decide +kernel)
    (combined.keeps_code rights image) rights scaledPC (shape.symm ▸ (arguments_fields s live).2.2.2)
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact combined.append (shape ▸ tail)

end Crypto.Kzg.BlobToPoly.X86_64
