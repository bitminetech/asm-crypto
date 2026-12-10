import Proofs.BlsG1InSubgroup.NativeLayout
import Proofs.ChaCha20.X86Initialize

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def resultBits : List Instr :=
  [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.setcc .e (.reg .rax),3⟩,
   ⟨.bin .and .b (.reg .rax) (.reg .r13),3⟩,⟨.bin .or .b (.reg .rax) (.reg .r12),3⟩,
   ⟨.movx .zero .d .b .rax (.reg .rax),3⟩]

def resultCode : List Instr :=
  resultBits ++ [⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]

open Crypto.BlsG1InSubgroup.Image
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def wrapperAt (adx : Bool) :=
  let bytes := if adx then x86ADXInstructions else x86Instructions
  instructionAt (decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes)

theorem result_decode (adx : Bool) :
    [613,616,619,622,625,628,632].map (wrapperAt adx) = resultCode.map some := by
  cases adx <;> decide +kernel

def boolWord (b : Bool) : Val := if b then 1#64 else 0#64

structure WordEffect (s t : Cpu) (valid : Bool) : Prop where
  value : t.regs.get .rax = boolWord valid
  memory : t.mem = s.mem
  destination : t.regs.get .rbp = s.regs.get .rbp
  sp : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip+15#64
  live : t.ms = none

theorem membership_word (s : Cpu) (live : s.ms = none) (pInf goodX zeroY : Bool)
    (p : Value.trunc .b (s.regs.get .r12) = boolWord pInf)
    (x : Value.trunc .b (s.regs.get .r13) = boolWord goodX)
    (y : (s.regs.get .rax = 0#64) ↔ zeroY = true) :
    WordEffect s (execute resultBits s) (pInf || (goodX && zeroY)) := by
  let test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
  let set : Instr := ⟨.setcc .e (.reg .rax),3⟩
  let and : Instr := ⟨.bin .and .b (.reg .rax) (.reg .r13),3⟩
  let or : Instr := ⟨.bin .or .b (.reg .rax) (.reg .r12),3⟩
  let extend : Instr := ⟨.movx .zero .d .b .rax (.reg .rax),3⟩
  let a := step test s
  let b := step set a
  let c := step and b
  let d := step or c
  have q : Value.trunc .q (s.getReg .q .rax &&& s.getReg .q .rax) = s.regs.get .rax := by simp [Cpu.getReg]
  have testEffect := step_test_reg_reg (len := 3) .q .rax .rax live
  have testedLive : a.ms = none := by
    change (step test s).ms = _
    rw [show step test s = _ from testEffect]
    exact live
  have tested : Cc.eval .e a.flags = zeroY := by
    change Cc.eval .e (step test s).flags = _
    rw [show step test s = _ from testEffect,q]
    change (Flags.logic .q (s.regs.get .rax) (s.oracle.bits s.oracle.cursor) s.flags).zf = _
    simp only [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
    exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans y)
  have setEffect := step_setcc_reg (s := a) (len := 3) .e .rax testedLive
  have setLive : b.ms = none := by
    change (step set a).ms = _
    rw [show step set a = _ from setEffect]
    exact testedLive
  have lowB : b.getReg .b .rax = boolWord zeroY := by
    change (step set a).getReg .b .rax = _
    rw [show step set a = _ from setEffect]
    simp [Cpu.getReg,Regs.get_set_same,tested,boolWord]
    cases zeroY <;> rfl
  have readB (r : GPR) (apart : r ≠ .rax) : b.getReg .b r = s.getReg .b r := by
    change (step set a).getReg .b r = _
    rw [show step set a = _ from setEffect]
    simp [Cpu.getReg,Regs.get_set_ne,apart,Ne.symm,show step test s = _ from testEffect,a]
  have andEffect := step_and_reg_reg (s := b) (len := 3) .b .rax .r13 setLive
  have andLive : c.ms = none := by
    change (step and b).ms = _
    rw [show step and b = _ from andEffect]
    exact setLive
  have lowC : c.getReg .b .rax = boolWord (goodX && zeroY) := by
    change (step and b).getReg .b .rax = _
    rw [show step and b = _ from andEffect,lowB,readB .r13 (by decide),show s.getReg .b .r13 = _ from x]
    simp only [Cpu.getReg,if_false, Bool.false_eq_true,Regs.get_set_same,Value.trunc_writeView,Value.trunc_trunc]
    cases goodX <;> cases zeroY <;> decide +kernel
  have keptP : c.getReg .b .r12 = boolWord pInf := by
    change (step and b).getReg .b .r12 = _
    rw [show step and b = _ from andEffect]
    have same : (b.regs.set .rax (Value.writeView .b (b.regs.get .rax)
        (Value.trunc .b (b.getReg .b .rax &&& b.getReg .b .r13)))).get .r12 = b.regs.get .r12 :=
      Regs.get_set_ne _ _ _ _ (by decide)
    change Value.trunc .b ((b.regs.set .rax _).get .r12) = _
    rw [same]
    exact (readB .r12 (by decide)).trans p
  have orEffect := step_or_reg_reg (s := c) (len := 3) .b .rax .r12 andLive
  have orLive : d.ms = none := by
    change (step or c).ms = _
    rw [show step or c = _ from orEffect]
    exact andLive
  have lowD : d.getReg .b .rax = boolWord (pInf || (goodX && zeroY)) := by
    change (step or c).getReg .b .rax = _
    rw [show step or c = _ from orEffect,lowC,keptP]
    simp only [Cpu.getReg,if_false, Bool.false_eq_true,Regs.get_set_same,Value.trunc_writeView,Value.trunc_trunc]
    cases pInf <;> cases goodX <;> cases zeroY <;> decide +kernel
  have finalEffect := step_movx (s := d) (len := 3) .zero .d .b .rax .rax orLive
  have sameReg (r : GPR) (h : .rax ≠ r) : d.regs.get r = s.regs.get r := by
    have before : a.regs.get r = s.regs.get r := by
      change (step test s).regs.get r = _
      rw [show step test s = _ from testEffect]
    have first : b.regs.get r = a.regs.get r := by
      change (step set a).regs.get r = _
      rw [show step set a = _ from setEffect,Regs.get_set_ne _ _ _ _ h]
    have second : c.regs.get r = b.regs.get r := by
      change (step and b).regs.get r = _
      rw [show step and b = _ from andEffect,Regs.get_set_ne _ _ _ _ h]
    have third : d.regs.get r = c.regs.get r := by
      change (step or c).regs.get r = _
      rw [show step or c = _ from orEffect,Regs.get_set_ne _ _ _ _ h]
    exact third.trans (second.trans (first.trans before))
  constructor
  · change (step extend d).regs.get .rax = _
    rw [show step extend d = _ from finalEffect,lowD,Regs.get_set_same]
    change Value.trunc .d (Value.zext .b (boolWord (pInf || (goodX && zeroY)))) = _
    cases pInf <;> cases goodX <;> cases zeroY <;> decide +kernel
  · change (step extend d).mem = _
    rw [show step extend d = _ from finalEffect]
    change (step or c).mem = _
    rw [show step or c = _ from orEffect]
    change (step and b).mem = _
    rw [show step and b = _ from andEffect]
    change (step set a).mem = _
    rw [show step set a = _ from setEffect]
    change (step test s).mem = _
    rw [show step test s = _ from testEffect]
  · change (step extend d).regs.get .rbp = _
    rw [show step extend d = _ from finalEffect,Regs.get_set_ne _ _ _ _ (by decide)]
    exact sameReg .rbp (by decide)
  · change (step extend d).regs.get .rsp = _
    rw [show step extend d = _ from finalEffect,Regs.get_set_ne _ _ _ _ (by decide)]
    exact sameReg .rsp (by decide)
  · have steps : d.rip = s.rip+12#64 := by
      change (step or c).rip = _
      rw [show step or c = _ from orEffect]
      change (step and b).rip+3#64 = _
      rw [show step and b = _ from andEffect]
      change (step set a).rip+3#64+3#64 = _
      rw [show step set a = _ from setEffect]
      change (step test s).rip+3#64+3#64+3#64 = _
      rw [show step test s = _ from testEffect]
      simp only [BitVec.add_assoc]
      rfl
    change (step extend d).rip = _
    rw [show step extend d = _ from finalEffect]
    change d.rip+3#64 = _
    rw [steps,BitVec.add_assoc]
    rfl
  · change (step extend d).ms = _
    rw [show step extend d = _ from finalEffect]
    exact orLive

structure ResultEffect (s t : Cpu) (valid : Bool) : Prop where
  written : t.mem = s.mem.writeSize .q (s.regs.get .rbp) (boolWord valid)
  status : t.regs.get .rax = 0#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip+21#64
  live : t.ms = none

theorem result_effect (s : Cpu) (live : s.ms = none) (pInf goodX zeroY : Bool)
    (p : Value.trunc .b (s.regs.get .r12) = boolWord pInf)
    (x : Value.trunc .b (s.regs.get .r13) = boolWord goodX)
    (y : (s.regs.get .rax = 0#64) ↔ zeroY = true) :
    ResultEffect s (execute resultCode s) (pInf || (goodX && zeroY)) := by
  let u := execute resultBits s
  let store : Instr := ⟨.mov .q (.mem (fromReg .rbp 0)) (.reg .rax),4⟩
  let v := step store u
  have value := membership_word s live pInf goodX zeroY p x y
  have moved := step_mov_mem_reg (s := u) (len := 4) .q (fromReg .rbp 0) .rax value.live rfl
  have storeEffect : v = {u with
      mem := s.mem.writeSize .q (s.regs.get .rbp) (boolWord (pInf || (goodX && zeroY))),
      rip := s.rip+19#64} := by
    change step store u = _
    rw [show step store u = _ from moved]
    have address : (fromReg .rbp 0).addr u (u.rip+4#64) = u.regs.get .rbp := by simp [fromReg,Ea.addr,Ea.offset]
    have fromRax : u.getReg .q .rax = u.regs.get .rax := by simp [Cpu.getReg]
    rw [address,fromRax,value.memory,value.destination,value.value,value.pc,BitVec.add_assoc]
    rfl
  have vLive : v.ms = none := by rw [storeEffect]; exact value.live
  change ResultEffect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ v) _
  rw [step_xor_reg_reg .d .rax .rax vLive,storeEffect]
  refine ⟨rfl,?_,?_,?_,value.live⟩
  · simp [Regs.get_set_same]
    rfl
  · rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact value.sp
  · change (s.rip+19#64)+2#64 = _
    rw [BitVec.add_assoc]
    rfl

#print axioms result_effect

end Crypto.BlsG1InSubgroup.X86_64
