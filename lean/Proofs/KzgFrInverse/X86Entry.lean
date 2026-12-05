import Proofs.KzgFrInverse.X86Code
import Proofs.HMACSHA256.X86Frame
import X86.Theorems

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers)

def powerBase (base : Val) : Val := base + BitVec.ofInt 64 x86PowerDelta
def productBase (base : Val) : Val := powerBase base + BitVec.ofInt 64 x86MultiplyDelta
def exponentAddress (base : Val) : Val := base + BitVec.ofNat 64 x86ExponentOffset

def inverseFrame : List Instr :=
  (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) ++ [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩]

def locateExponent : Instr :=
  ⟨.lea .q .rdx { ripRel := true, disp := BitVec.ofNat 64 (x86ExponentOffset - x86PowerCall) }, 7⟩

def callPower : Instr := ⟨.call (.rel (BitVec.ofInt 64 (x86PowerDelta - (x86PowerCall + 5)))), 5⟩

theorem inverse_entry_decode :
    (decoded x86InverseInstructions).map (fun instructions => instructions.take 9 |>.map Prod.snd) =
      some (inverseFrame ++ [locateExponent, callPower]) := by decide +kernel

def framed (s : Cpu) : Cpu :=
  let pushed := saveSlots.foldl saveRegister s
  {pushed with
    regs := pushed.regs.set .rsp (pushed.regs.get .rsp - 8#64)
    flags := Flags.sub .q (pushed.regs.get .rsp) 8#64 pushed.flags
    rip := pushed.rip + 4#64}

theorem frame_effect (s : Cpu) (live : s.ms = none) : execute inverseFrame s = framed s := by
  have pushes := run_save_registers saveSlots s live
  change execute (saveSlots.map (fun (r, len) => ⟨.push .q (.reg r), len⟩)) s = _ at pushes
  rw [inverseFrame, execute_append, pushes]
  let p := saveSlots.foldl saveRegister s
  have active : p.ms = none := live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ p = _
  rw [step_sub_reg_imm _ _ _ active, Value.writeView_q, Value.trunc_q]
  simp [Cpu.getReg, Flags.subResult, framed, p, Value.trunc_q]

theorem framed_pc (s : Cpu) : (framed s).rip = s.rip + 14#64 := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

theorem framed_stack (s : Cpu) : (framed s).regs.get .rsp = s.regs.get .rsp - 56#64 := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same, BitVec.sub_sub]
  rfl

set_option maxHeartbeats 3000000 in
theorem locate_effect (s : Cpu) (live : s.ms = none) :
    step locateExponent (framed s) =
    {(framed s) with
      regs := (framed s).regs.set .rdx (exponentAddress s.rip)
      rip := s.rip + 21#64} := by
  have active : (framed s).ms = none := live
  have offset : 14#64 + (7#64 + BitVec.ofNat 64 (x86ExponentOffset - x86PowerCall)) =
      BitVec.ofNat 64 x86ExponentOffset := by decide +kernel
  simp [locateExponent, step, Cpu.stopped, active, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, framed_pc, BitVec.add_assoc, offset, exponentAddress]
  rfl

theorem call_effect {base : Val} (s : Cpu) (pc : s.rip = base + 21#64) (live : s.ms = none)
    (target : canonical (powerBase base) = true) :
    step callPower s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 26#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := powerBase base} := by
  have address : s.rip + 5#64 + BitVec.ofInt 64 (x86PowerDelta - (x86PowerCall + 5)) = powerBase base := by
    rw [pc, powerBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ret : s.rip + 5#64 = base + 26#64 := by rw [pc, BitVec.add_assoc]; rfl
  unfold callPower
  rw [step_call_rel _ live (by rw [address]; exact target), address, ret]
  rfl

end Crypto.Kzg.FrInverse.X86_64
