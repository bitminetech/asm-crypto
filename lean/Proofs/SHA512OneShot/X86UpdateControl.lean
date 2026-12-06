import Proofs.SHA512Block.X86SeedUpdateControl
import Proofs.Poly1305.X86MacFragments

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64

structure UpdateBlockGate (s out : Cpu) : Prop where
  pc : out.rip = s.rip + (if s.regs.get .r12 >>> 7 = 0#64 then 30#64 else 9#64)
  count : out.regs.get .rdx = s.regs.get .r12 >>> 7
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  source : out.regs.get .rbp = s.regs.get .rbp
  state : out.regs.get .rbx = s.regs.get .rbx
  length : out.regs.get .r12 = s.regs.get .r12
  memory : out.mem = s.mem

theorem updateBlockGate_effect (s : Cpu) (live : s.ms = none)
    (target : s.regs.get .r12 >>> 7 = 0#64 → canonical (s.rip + 30#64) = true) :
    UpdateBlockGate s (run updateNoBlocksCode s) := by
  let mov : Instr := ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  let shift : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 7#8), 4⟩
  let moved := step mov s
  let shifted := step shift moved
  have move : moved = {s with regs := s.regs.set .rdx (s.regs.get .r12), rip := s.rip + 3#64} := by
    simp [moved, mov, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q]
  have shiftEffect : shifted.rip = s.rip + 7#64 ∧ shifted.ms = none ∧ shifted.flags.zf = (s.regs.get .r12 >>> 7 == 0#64) ∧
      shifted.regs = s.regs.set .rdx (s.regs.get .r12 >>> 7) ∧ shifted.mem = s.mem := by
    simp (config := {decide := true}) [shifted, move, shift, step, Cpu.stopped, live,
       Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Cpu.getReg,
      Flags.shiftCount, Value.trunc_q, Value.writeView, Regs.get_set_same,
      BitVec.add_assoc]
    unfold Flags.shiftFlags
    simp [Flags.fromResult, Value.isZero, Value.trunc_q]
  change UpdateBlockGate s (step ⟨.jcc .e 21#64, 2⟩ shifted)
  rw [step_jcc _ _ shiftEffect.2.1 (fun taken => by
    have isZero : s.regs.get .r12 >>> 7 = 0#64 := by
      simpa [Cc.eval, shiftEffect.2.2.1] using taken
    rw [shiftEffect.1]
    simpa only [BitVec.add_assoc] using target isZero)]
  by_cases empty : s.regs.get .r12 >>> 7 = 0#64 <;> constructor <;> simp [empty, Cc.eval, shiftEffect.1, shiftEffect.2.1, shiftEffect.2.2.1, shiftEffect.2.2.2.1, shiftEffect.2.2.2.2,
    Regs.get_set_ne, BitVec.add_assoc]

def updateFullArguments : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
    ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩, ⟨.shift .shl .q (.reg .rax) (.imm8 7#8), 4⟩,
    ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩]

def updateBlockCall : Instr := ⟨.call (.rel 340#64), 5⟩

set_option maxRecDepth 8192 in
theorem updateBlockCall_decodes : ((updateImage.drop 42).take 6).mapM seedDecode =
    some (updateFullArguments ++ [updateBlockCall]) := by decide +kernel

open Crypto.Poly1305.X86_64 (move move_effect)

private def updateShift : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 7#8), 4⟩
private def advanceSource : Instr := ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩

private theorem updateShift_effect (s : Cpu) (live : s.ms = none) :
    let out := step updateShift s
    out.regs = s.regs.set .rax (s.regs.get .rax <<< 7) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 4#64 ∧ out.ms = none := by
  simp (config := {decide := true}) [updateShift, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.shiftCount, Value.trunc_q, Value.writeView_q]

private theorem advanceSource_effect (s : Cpu) (live : s.ms = none) :
    let out := step advanceSource s
    out.regs = s.regs.set .rbp (s.regs.get .rbp + s.regs.get .rax) ∧
      out.mem = s.mem ∧ out.rip = s.rip + 3#64 ∧ out.ms = none := by
  rw [advanceSource, step_add_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q, Value.writeView_q, live, Flags.addResult]

structure FullArguments (s out : Cpu) : Prop where
  hash : out.regs.get .rdi = s.regs.get .rbx
  input : out.regs.get .rsi = s.regs.get .rbp
  count : out.regs.get .rdx = s.regs.get .rdx
  nextInput : out.regs.get .rbp = s.regs.get .rbp + (s.regs.get .rdx <<< 7)
  bytes : out.regs.get .r12 = s.regs.get .r12
  context : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = s.rip + 16#64
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem fullArguments_effect (s : Cpu) (live : s.ms = none) :
    FullArguments s (run updateFullArguments s) := by
  let a := step (move .rdi .rbx) s
  let b := step (move .rsi .rbp) a
  let c := step (move .rax .rdx) b
  let d := step updateShift c
  let e := step advanceSource d
  have first := move_effect s .rdi .rbx live
  have second := move_effect a .rsi .rbp (by rw [show a = _ from first]; exact live)
  have third := move_effect b .rax .rdx (by rw [show b = _ from second, show a = _ from first]; exact live)
  have next := updateShift_effect c (by rw [show c = _ from third, show b = _ from second, show a = _ from first]; exact live)
  have final := advanceSource_effect d next.2.2.2
  have overwrite (r : Regs) (a b : Val) : (r.set .rax a).set .rax b = r.set .rax b := by
    cases r <;> rfl
  have regs : e.regs =
      ((((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set .rax
        (s.regs.get .rdx <<< 7))).set .rbp (s.regs.get .rbp + (s.regs.get .rdx <<< 7)) := by
    rw [show e.regs = _ from final.1, show d.regs = _ from next.1, show c = _ from third,
      show b = _ from second, show a = _ from first]
    simp [Regs.get_set_ne, Regs.get_set_same, overwrite]
  change FullArguments s e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, final.2.2.2⟩
  all_goals first
    | rw [regs]; simp [Regs.get_set_ne, Regs.get_set_same]
    | rw [show e.rip = _ from final.2.2.1, show d.rip = _ from next.2.2.1,
        show c = _ from third, show b = _ from second, show a = _ from first]; simp [BitVec.add_assoc]
    | rw [show e.mem = _ from final.2.1, show d.mem = _ from next.2.1,
        show c = _ from third, show b = _ from second, show a = _ from first]

structure FullCall (s out : Cpu) : Prop where
  hash : out.regs.get .rdi = s.regs.get .rbx
  input : out.regs.get .rsi = s.regs.get .rbp
  count : out.regs.get .rdx = s.regs.get .rdx
  nextInput : out.regs.get .rbp = s.regs.get .rbp + (s.regs.get .rdx <<< 7)
  bytes : out.regs.get .r12 = s.regs.get .r12
  context : out.regs.get .rbx = s.regs.get .rbx
  pc : out.rip = s.rip + 361#64
  stack : out.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 21#64)
  live : out.ms = none

theorem fullCall_effect (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip + 361#64) = true) :
    FullCall s (step updateBlockCall (run updateFullArguments s)) := by
  let args := run updateFullArguments s
  have passed := fullArguments_effect s live
  have pc : (run updateFullArguments s).rip + 5#64 + 340#64 = s.rip + 361#64 := by
    rw [passed.pc]
    simp [BitVec.add_assoc]
  have resume : (run updateFullArguments s).rip + 5#64 = s.rip + 21#64 := by
    rw [passed.pc]
    simp [BitVec.add_assoc]
  change FullCall s (step ⟨.call (.rel 340#64), 5⟩ args)
  rw [step_call_rel _ passed.live (by rw [pc]; exact canonicalTarget)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, passed.live⟩
  all_goals
    simp [pc, resume, passed.hash, passed.input, passed.count, passed.nextInput, passed.bytes, passed.context,
      passed.stack, passed.memory, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

end Crypto.SHA512OneShot.X86_64
