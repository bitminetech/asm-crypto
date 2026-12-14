import Proofs.Secp256k1ModPow.X86Code

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.X25519.Invert.X86_64 (selectLimb shiftByCL testLowBit select_limb_effect shift_data test_data)

def exponentAddress (s : Cpu) (i : Fin 256) : Val := s.regs.get .rbp + BitVec.ofNat 64 (8 * (i.val / 64))

def exponentPrefix : List Instr := [move .rax .r13, selectLimb, exponentLoad, countMove]

theorem prefix_shape : examineBit = exponentPrefix ++ [shiftByCL, testLowBit, skip] := rfl

theorem load_effect (s : Cpu) (live : s.ms = none) :
    step exponentLoad s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rbp + s.regs.get .rax * 8#64))
      rip := s.rip + 5#64} := by
  rw [exponentLoad, step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.readMem, Cpu.setReg, Cpu.setRip, Value.writeView_q, exponentOperand, Ea.addr, Ea.offset, Scale.toVal]

private theorem count_effect (s : Cpu) (live : s.ms = none) (fit : Value.trunc .d (s.regs.get .r13) = s.regs.get .r13) :
    step countMove s = {s with regs := s.regs.set .rcx (s.regs.get .r13), rip := s.rip + 3#64} := by
  rw [countMove, step_mov_reg_reg _ _ _ live]
  simp [Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, fit]

structure ExponentReady (s out : Cpu) (i : Fin 256) : Prop where
  pc : out.rip = s.rip + 15#64
  live : out.ms = none
  loaded : out.regs.get .rax = s.mem.readSize .q (exponentAddress s i)
  count : out.regs.get .rcx = BitVec.ofNat 64 i.val
  memory : out.mem = s.mem

set_option maxHeartbeats 4000000 in
theorem exponent_prefix (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) : ExponentReady s (execute exponentPrefix s) i := by
  let moved := step (move .rax .r13) s
  let shifted := step selectLimb moved
  let loaded := step exponentLoad shifted
  have movedEq := move_effect s .rax .r13 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms movedEq).trans live
  obtain ⟨selected, shiftPC, _, shiftMem, shiftLive⟩ := select_limb_effect moved movedLive
  have movedVal : moved.regs.get .rax = BitVec.ofNat 64 i.val := by
    change (step (move .rax .r13) s).regs.get .rax = _
    rw [movedEq, Regs.get_set_same, counter]
  have quotient : shifted.regs.get .rax = BitVec.ofNat 64 (i.val / 64) := by
    rw [show shifted.regs.get .rax = _ from selected, movedVal]
    have checked : ∀ i : Fin 256, BitVec.ofNat 64 i.val >>> 6 = BitVec.ofNat 64 (i.val / 64) := by decide +kernel
    exact checked i
  have shiftPC : shifted.rip = s.rip + 7#64 := by
    rw [show shifted.rip = _ from shiftPC, show moved.rip = s.rip + 3#64 from congrArg Cpu.rip movedEq, BitVec.add_assoc]
    rfl
  have sameBase : shifted.regs.get .rbp = s.regs.get .rbp := by
    change (step selectLimb (step (move .rax .r13) s)).regs.get .rbp = _
    rw [movedEq]
    simp [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc_q,
      Value.writeView_q, Regs.get_set_ne, Regs.get_set_same]
  have sameCount : shifted.regs.get .r13 = s.regs.get .r13 := by
    change (step selectLimb (step (move .rax .r13) s)).regs.get .r13 = _
    rw [movedEq]
    simp [selectLimb, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.trunc_q,
      Value.writeView_q, Regs.get_set_ne, Regs.get_set_same]
  have movedMemory : moved.mem = s.mem := by
    change (step (move .rax .r13) s).mem = s.mem
    rw [movedEq]
  have shiftMem : shifted.mem = s.mem := shiftMem.trans movedMemory
  have effect := load_effect shifted shiftLive
  have loadCount : loaded.regs.get .r13 = BitVec.ofNat 64 i.val := by
    change (step exponentLoad shifted).regs.get .r13 = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .r13), sameCount, counter]
  have wide : Value.trunc .d (loaded.regs.get .r13) = loaded.regs.get .r13 := by
    rw [loadCount]
    have checked : ∀ i : Fin 256, Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val := by decide +kernel
    exact checked i
  have loadPC : loaded.rip = shifted.rip + 5#64 := congrArg Cpu.rip effect
  have loadLive : loaded.ms = none := (congrArg Cpu.ms effect).trans shiftLive
  have loadMem : loaded.mem = s.mem := (congrArg Cpu.mem effect).trans shiftMem
  have value : loaded.regs.get .rax = s.mem.readSize .q (exponentAddress s i) := by
    change (step exponentLoad shifted).regs.get .rax = _
    rw [effect, Regs.get_set_same, quotient, sameBase, shiftMem, exponentAddress,
      ← show BitVec.ofNat 64 8 = 8#64 by rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  change ExponentReady s (step countMove loaded) i
  rw [count_effect loaded loadLive wide]
  refine ⟨?_, loadLive, ?_, ?_, loadMem⟩
  · change loaded.rip + 3#64 = _
    rw [loadPC, shiftPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [show ({ loaded with regs := loaded.regs.set .rcx (loaded.regs.get .r13), rip := loaded.rip + 3#64 } : Cpu).regs.get .rax =
      loaded.regs.get .rax from Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rax)]
    exact value
  · change (loaded.regs.set .rcx (loaded.regs.get .r13)).get .rcx = _
    rw [Regs.get_set_same, loadCount]

set_option maxHeartbeats 3000000 in
theorem branch_effect (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (target : canonical (s.rip + 43#64) = true) :
    let out := execute examineBit s
    out.rip = (if (s.mem.readSize .q (exponentAddress s i)).getLsbD (i.val % 64) then s.rip + 22#64 else s.rip + 43#64) ∧
      out.ms = none ∧ out.mem = s.mem := by
  let pre := execute exponentPrefix s
  let shifted := step shiftByCL pre
  let tested := step testLowBit shifted
  have ready : ExponentReady s pre i := exponent_prefix s i live counter
  obtain ⟨word, next, shiftLive, shiftMem⟩ := shift_data pre ready.live
  obtain ⟨flag, further, testLive, testMem⟩ := test_data shifted shiftLive
  have bit : (shifted.regs.get .rax).getLsbD 0 = (s.mem.readSize .q (exponentAddress s i)).getLsbD (i.val % 64) := by
    change ((step shiftByCL pre).regs.get .rax).getLsbD 0 = _
    have fit : i.val < 2 ^ 64 := by have := i.isLt; omega
    have countNat : (BitVec.ofNat 64 i.val).toNat = i.val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    rw [word, ready.loaded, ready.count, countNat, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  have endPC : tested.rip + 2#64 = s.rip + 22#64 := by
    rw [show tested.rip = _ from further, show shifted.rip = _ from next, ready.pc]
    simp only [BitVec.add_assoc]
    rfl
  have jumpPC : tested.rip + 2#64 + 21#64 = s.rip + 43#64 := by rw [endPC, BitVec.add_assoc]; rfl
  rw [prefix_shape, execute_append]
  change (step ⟨.jcc .e 21#64, 2⟩ tested).rip = _ ∧ (step ⟨.jcc .e 21#64, 2⟩ tested).ms = _ ∧
    (step ⟨.jcc .e 21#64, 2⟩ tested).mem = _
  rw [step_jcc _ _ testLive (by intro _; rwa [jumpPC])]
  refine ⟨?_, testLive, testMem.trans (shiftMem.trans ready.memory)⟩
  change (if Cc.e.eval (step testLowBit shifted).flags then tested.rip + 2#64 + 21#64 else tested.rip + 2#64) = _
  rw [flag, bit, jumpPC, endPC]
  cases (s.mem.readSize .q (exponentAddress s i)).getLsbD (i.val % 64) <;> rfl

end Crypto.Secp256k1.ModPow.X86_64
