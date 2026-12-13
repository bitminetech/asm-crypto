import Proofs.KzgShiftVals.X86Calls
import Proofs.KzgShiftVals.X86Control

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect step_add_operand)

def valueArguments (s : Cpu) : Cpu := execute valueOperands s

def powerArguments (s : Cpu) : Cpu := execute powerOperands s

theorem shift_effect (s : Cpu) (live : s.ms = none) :
    step scaleIndex s = {s with
      regs := s.regs.set .rdi (s.regs.get .rdi <<< 5)
      flags := Flags.shiftFlags .shl .q (s.regs.get .rdi) (s.regs.get .rdi <<< 5) 5
        (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
        (s.oracle.bits (s.oracle.cursor + 1 + 1)) s.flags
      rip := s.rip + 4#64
      oracle := s.oracle.draw.2.draw.2.draw.2} := by
  simp (config := {decide := true}) [scaleIndex, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, show Flags.shiftCount .q 5#8 = 5 from rfl]

structure Arguments (s t : Cpu) (dst src rl : Val) (len : Nat) : Prop where
  rip : t.rip = s.rip + BitVec.ofNat 64 len
  destination : t.regs.get .rdx = dst
  left : t.regs.get .rdi = src
  right : t.regs.get .rsi = rl
  stack : t.regs.get .rsp = s.regs.get .rsp
  keep : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List GPR), t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  live : t.ms = none

private theorem arguments_fields (s t : Cpu) (a b c : Val) (width : Nat)
    (registers : t.regs = ((s.regs.set .rdi a).set .rsi b).set .rdx c)
    (pc : t.rip = s.rip + BitVec.ofNat 64 width)
    (mem : t.mem = s.mem) (live : t.ms = none) :
    Arguments s t c a b width := by
  refine ⟨pc, ?_, ?_, ?_, ?_, ?_, mem, live⟩
  · rw [registers]; simp
  · rw [registers]; simp
  · rw [registers]; simp
  · rw [registers]; simp
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [registers] <;> simp

private def stackTo (r : GPR) : Instr := ⟨.lea .q r {base := some .rsp}, 4⟩

private theorem stack_lea (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (stackTo r) s = {s with regs := s.regs.set r (s.regs.get .rsp), rip := s.rip + 4#64} := by
  rw [stackTo, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

private theorem factor_lea (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .r12}, 4⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .r12), rip := s.rip + 4#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

private theorem scratch_lea (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s =
      {s with regs := s.regs.set .rdx (s.regs.get .rsp + 32#64), rip := s.rip + 5#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

theorem power_fields (s : Cpu) (live : s.ms = none) :
    Arguments s (powerArguments s) (s.regs.get .rsp + 32#64) (s.regs.get .rsp) (s.regs.get .r12) 13 := by
  let a := step (stackTo .rdi) s
  let b := step ⟨.lea .q .rsi {base := some .r12}, 4⟩ a
  have first := stack_lea s .rdi live
  have liveA : a.ms = none := (congrArg Cpu.ms first).trans live
  have second := factor_lea a liveA
  have liveB : b.ms = none := (congrArg Cpu.ms second).trans liveA
  have third := scratch_lea b liveB
  have exactState : powerArguments s =
      { s with
        regs := ((s.regs.set .rdi (s.regs.get .rsp)).set .rsi (s.regs.get .r12)).set .rdx (s.regs.get .rsp + 32#64)
        rip := s.rip + 13#64} := by
    change step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ b = _
    rw [third, show b = _ from second, show a = _ from first]
    simp [BitVec.add_assoc]
  rw [exactState]
  exact arguments_fields _ _ _ _ _ _ rfl rfl rfl live

def addArray : Instr := ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩

theorem add_array (s : Cpu) (live : s.ms = none) :
    step addArray s = { s with
      regs := s.regs.set .rdi (s.regs.get .rdi + s.regs.get .rbx)
      rip := s.rip + 3#64
      flags := Flags.add .q (s.regs.get .rdi) (s.regs.get .rbx) s.flags } := by
  rw [addArray, step_add_operand _ _ _ _ live rfl]
  simp [Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView_q,
    Crypto.Poly1305.addWord_add]

set_option maxRecDepth 12000 in
theorem value_fields (s : Cpu) (live : s.ms = none) :
    let dst := (s.regs.get .r13 <<< 5) + s.regs.get .rbx
    Arguments s (valueArguments s) (s.regs.get .rsp + 32#64) dst (s.regs.get .rsp) 19 := by
  let a := step (move .rdi .r13) s
  let b := step scaleIndex a
  let c := step addArray b
  let d := step (stackTo .rsi) c
  have aFields := move_effect s .rdi .r13 live
  have aLive : a.ms = none := (congrArg Cpu.ms aFields).trans live
  have bFields := shift_effect a aLive
  have bLive : b.ms = none := (congrArg Cpu.ms bFields).trans aLive
  have cFields := add_array b bLive
  have cLive : c.ms = none := (congrArg Cpu.ms cFields).trans bLive
  have dFields := stack_lea c .rsi cLive
  have dLive : d.ms = none := (congrArg Cpu.ms dFields).trans cLive
  have terminal := scratch_lea d dLive
  have fold : valueArguments s = step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ d := rfl
  dsimp only
  apply arguments_fields
  all_goals
    rw [fold, terminal, show d = _ from dFields, show c = _ from cFields,
      show b = _ from bFields, show a = _ from aFields] <;>
      simp [BitVec.add_assoc, live]

end Crypto.Kzg.ShiftVals.X86_64
