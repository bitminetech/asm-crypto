import Proofs.KzgRootsOfUnity.X86LoopControl
import Proofs.Poly1305.X86Init

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move)
open Crypto.Poly1305 (addWord_add)
open Crypto.Baseline (Region)

private theorem previous_addr (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {base := some .rdi, disp := -32#64}, 4⟩ s =
      {s with regs := s.regs.set .rsi (s.regs.get .rdi - 32#64), rip := s.rip + 4#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q, BitVec.sub_eq_add_neg]

private theorem point_addr (s : Cpu) (live : s.ms = none) :
    step (stackAddress .rdx 32) s =
      {s with regs := s.regs.set .rdx (s.regs.get .rsp + 32#64), rip := s.rip + 5#64} := by
  rw [stackAddress, step_lea _ _ _ live rfl]
  simp [Ea.offset, Value.writeView_q]

theorem loop_args (s : Cpu) (live : s.ms = none) :
    let u := execute loopArguments s
    let destination := (s.regs.get .r12 <<< (5 : Nat)) + s.regs.get .rbx
    u.regs = ((s.regs.set .rdi destination).set .rsi (destination - 32#64)).set .rdx (s.regs.get .rsp + 32#64) ∧
      u.rip = s.rip + 19#64 ∧ u.mem = s.mem ∧ u.ms = none := by
  let moved := step (move .rdi .r12) s
  let scaled := step ⟨.shift .shl .q (.reg .rdi) (.imm8 5), 4⟩ moved
  let added := step ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ scaled
  let previous := step ⟨.lea .q .rsi {base := some .rdi, disp := -32#64}, 4⟩ added
  let point := step (stackAddress .rdx 32) previous
  have m := Crypto.Poly1305.X86_64.move_effect s .rdi .r12 live
  have ml : moved.ms = none := by rw [show moved = _ from m]; exact live
  have scaledFacts : scaled.regs = s.regs.set .rdi (s.regs.get .r12 <<< (5 : Nat)) ∧
      scaled.rip = s.rip + 7#64 ∧ scaled.mem = s.mem ∧ scaled.ms = none := by
    dsimp only [scaled]
    rw [step_shift_reg_nonzero .shl .q .rdi _ ml (by decide), show moved = _ from m]
    simp (config := {decide := true}) [Flags.shiftCount, Cpu.getReg, Value.writeView_q, Value.trunc_q,
      Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]
  have Add := Crypto.Poly1305.X86_64.step_add_operand scaled .rdi (.reg .rbx) 3 scaledFacts.2.2.2 rfl
  have addedFacts :
      added.regs = s.regs.set .rdi ((s.regs.get .r12 <<< (5 : Nat)) + s.regs.get .rbx) ∧
      added.rip = s.rip + 10#64 ∧ added.mem = s.mem ∧ added.ms = none := by
    dsimp only [added]
    rw [Add]
    simp (config := {decide := true}) [Cpu.readOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q,
      addWord_add, Cpu.getReg, scaledFacts.1, scaledFacts.2.1, scaledFacts.2.2.1, scaledFacts.2.2.2,
      Regs.get_set_ne, BitVec.add_assoc]
  have prev := previous_addr added addedFacts.2.2.2
  have pLive : previous.ms = none := by rw [show previous = _ from prev]; exact addedFacts.2.2.2
  have res := point_addr previous pLive
  change point.regs = _ ∧ point.rip = _ ∧ point.mem = _ ∧ point.ms = _
  rw [show point = _ from res, show previous = _ from prev]
  simp (config := {decide := true}) [addedFacts.1, addedFacts.2.1, addedFacts.2.2.1, addedFacts.2.2.2,
    Regs.get_set_ne, BitVec.add_assoc]

def productCode := loopArguments ++ [nearCall x86MultiplyDelta x86MultiplyCall]

def calledProduct (s : Cpu) := execute productCode s

theorem call_product_effect {base : Val} {s : Cpu} (site : s.rip = base + 0xab#64)
    (live : s.ms = none) (target : canonical (multiplyBase base) = true) :
    let p := execute loopArguments s
    calledProduct s = {p with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0xc3#64),
      regs := p.regs.set .rsp (s.regs.get .rsp - 8#64),
      rip := multiplyBase base} := by
  let p := execute loopArguments s
  obtain ⟨regs, pc, mem, alive⟩ := loop_args s live
  have stack : p.regs.get .rsp = s.regs.get .rsp := by
    dsimp only [p]
    rw [regs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have callPC : p.rip = base + 0xbe#64 := by
    dsimp only [p]
    rw [pc, site, BitVec.add_assoc]
    rfl
  have destination : p.rip + 5#64 + BitVec.ofInt 64 (x86MultiplyDelta - x86MultiplyCall - 5) =
      multiplyBase base := by
    rw [callPC, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ret : p.rip + 5#64 = base + 0xc3#64 := by rw [callPC, BitVec.add_assoc]; rfl
  unfold calledProduct productCode
  rw [execute_append]
  change step (nearCall x86MultiplyDelta x86MultiplyCall) p = _
  rw [call_effect _ _ _ alive (destination.symm ▸ target), destination, ret, stack, mem]

end Crypto.Kzg.RootsOfUnity.X86_64
