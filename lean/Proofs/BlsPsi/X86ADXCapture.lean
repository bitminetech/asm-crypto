import Proofs.BlsPsi.X86ADXFragments
import Proofs.BlsFp2Neg.X86Entry
import Proofs.BlsFpMul.X86Code
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state caller_enter_execution execute_append)
open Crypto.HMACSHA256.X86_64 (pushedMemory move_reg returnCode)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFpMul.X86_64 (mov)

def moveAddress (dst src : GPR) (offset : Val) (width : Nat) : Instr :=
  ⟨.lea .q dst (fromReg src offset),width⟩

def clearLo (r : GPR) : Instr := ⟨.bin .xor .d (.reg r) (.reg r),if r = .r13 then 3 else 2⟩

def captureTail : List Instr := [mov .rbp .rdi,mov .rbx .rsi,clearLo .r13,moveAddress .rcx .rbp 192 7,clearLo .rax]
def capture : List Instr := callerEnter 296#64 7 ++ captureTail

theorem entry_checked : checkPacket 0 capture = true := by decide +kernel


structure Captured (s t : Cpu) : Prop where
  rsp : t.regs.get .rsp = s.regs.get .rsp-344#64
  point : t.regs.get .rbp = s.regs.get .rdi
  result : t.regs.get .rbx = s.regs.get .rsi
  scan : t.regs.get .rcx = s.regs.get .rdi+192#64
  accu : t.regs.get .rax = 0#64
  mask : t.regs.get .r13 = 0#64
  pc : t.rip = s.rip+35#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none

theorem cleared (s : Cpu) (r : GPR) (live : s.ms = none) :
    step (clearLo r) s =
      {s with
        regs := s.regs.set r 0#64,
        rip := s.rip+BitVec.ofNat 64 (clearLo r).len,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := s.oracle.draw.2} := by
  rw [clearLo,step_xor_reg_reg .d r r live]
  simp [Cpu.getReg,BitVec.xor_self,clearLo,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,Cpu.setReg,
    Value.writeView,Value.trunc,Size.mask,Size.bits,Oracle.draw]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture,execute_append,caller_enter_execution _ _ _ live]
  let q := enteredCaller s 296#64 7
  obtain ⟨active,atPC,regs,mem⟩ := entered_caller_state s 296#64 7
  have qlive : q.ms = none := active.trans live
  have qpc : q.rip = s.rip+17#64 := atPC
  have qr : q.regs = s.regs.set .rsp (callerStack s 296#64) := regs
  let savedInput := step (mov .rbp .rdi) q
  let moved := step (mov .rbx .rsi) savedInput
  let zeroed := step (clearLo .r13) moved
  let address := step (moveAddress .rcx .rbp 192 7) zeroed
  have input := move_reg q .rbp .rdi 3 qlive
  have inputLive : savedInput.ms = none := (congrArg Cpu.ms input).trans qlive
  have move := move_reg savedInput .rbx .rsi 3 inputLive
  have ml : moved.ms = none := (congrArg Cpu.ms move).trans inputLive
  have zero := cleared moved .r13 ml
  have zl : zeroed.ms = none := (congrArg Cpu.ms zero).trans ml
  have addr := lea_reg zeroed .rcx .rbp 192 7 zl
  have al : address.ms = none := (congrArg Cpu.ms addr).trans zl
  have finish := cleared address .rax al
  change Captured s (step (clearLo .rax) address)
  rw [finish]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,al⟩
  · rw [show address = _ from addr,show zeroed = _ from zero,show moved = _ from move,show savedInput = _ from input]
    simp (config := {decide := true}) only [qr,Regs.get_set_same,Regs.get_set_ne,callerStack,if_neg,BitVec.sub_sub]
    rfl
  · rw [show address = _ from addr,show zeroed = _ from zero,show moved = _ from move,show savedInput = _ from input]
    simp (config := {decide := true}) only [qr,Regs.get_set_same,Regs.get_set_ne,if_neg]
  · rw [show address = _ from addr,show zeroed = _ from zero,show moved = _ from move,show savedInput = _ from input]
    simp (config := {decide := true}) only [qr,Regs.get_set_same,Regs.get_set_ne,if_neg]
  · rw [show address = _ from addr,show zeroed = _ from zero,show moved = _ from move,show savedInput = _ from input]
    simp (config := {decide := true}) only [qr,Regs.get_set_same,Regs.get_set_ne,if_neg]
    rfl
  · exact Regs.get_set_same address.regs .rax 0#64
  · change (address.regs.set .rax 0#64).get .r13 = _
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.r13),show address = _ from addr,show zeroed = _ from zero]
    simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same]
  · rw [show address = _ from addr,show zeroed = _ from zero,show moved = _ from move,show savedInput = _ from input]
    change q.rip+3#64+3#64+3#64+7#64+2#64 = _
    rw [qpc]
    simp only [BitVec.add_assoc]
    rfl
  · exact (congrArg Cpu.mem addr).trans ((congrArg Cpu.mem zero).trans ((congrArg Cpu.mem move).trans ((congrArg Cpu.mem input).trans mem)))

end Crypto.BlsPsi.X86_64.ADX
