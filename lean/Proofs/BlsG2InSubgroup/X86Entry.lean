import Proofs.BlsG2InSubgroup.X86Sites

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

def localSlots (s : Cpu) := locations (s.regs.get .rdi) (s.regs.get .rsp + 288#64) (s.regs.get .rsp)
def loc (s : Cpu) := locations (s.regs.get .rdi) (activeStack s + 288#64) (activeStack s)

structure Moved (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = s.rip + 17#64
  sp : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  flag : t.regs.get .r13 = s.regs.get .rsi
  bankEq : bank t = localSlots s

theorem move_effect (s : Cpu) (live : s.ms = none) : Moved s (execute savePointers s) := by
  constructor <;> simp (config := {decide := true}) [bank,localSlots,Crypto.BlsFp2Add.X86_64.lea_reg,savePointers,move,execute,
    Crypto.Poly1305.X86_64.step_mov,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
    Cpu.setRip,Cpu.setReg,Cpu.getReg,Value.writeView,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

theorem move_events (s : Cpu) (live : s.ms = none) :
    parentTrace savePointers s = [(s.rip,move .r13 .rsi,[]),(s.rip+3#64,move .rbx .rsp,[]),
      (s.rip+6#64,move .rbp .rdi,[]),(s.rip+9#64,⟨.lea .q .r12 (fromReg .rsp 288#64),8⟩,[])] := by
  simp (config := {decide := true}) [savePointers,move,parentTrace,Crypto.Poly1305.X86_64.step_mov,
    live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setReg,Cpu.getReg,
    Value.writeView,BitVec.add_assoc]
  repeat first | constructor | rfl

variable [FeatureProfile]
structure Ready (base : Val) (n : Site) (s u : Cpu) : Prop where
  live : u.ms = none
  pc : u.rip = target base (op n).callee
  sp : u.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : u.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (atIndex base (n.val+1))
  flag : u.regs.get .r13 = s.regs.get .r13
  bankEq : bank u = bank s
  args : Arguments (bank s) (u.regs.get .rdi) (u.regs.get .rsi) (u.regs.get .rdx) (op n)

theorem ready (base : Val) (n : Site) (s : Cpu) (live : s.ms = none) :
    Ready base n s (prepare base n s) := by
  have h := setup_effect n s live
  refine ⟨h.live,rfl,?_,?_,?_,?_,?_⟩
  · simp only [prepare,called,Regs.get_set_same,h.stack]
  · simp only [prepare,called,h.stack,h.memory,atIndex,(sites n).2.2.1]
  · simp (config := {decide := true}) only [prepare,called,Regs.get_set_ne,h.flag]
  · simp (config := {decide := true}) only [bank,prepare,called,Regs.get_set_ne,h.src,h.work,h.dst]
  · simpa (config := {decide := true}) only [prepare,called,Regs.get_set_ne] using h.args

theorem prefix_public (n : Site) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    prefixEvents n s = prefixEvents n t := by
  rw [prefixEvents,prefixEvents,setup_public _ pc ls lt,pc,stack]

#print axioms ready
end Crypto.BlsG2InSubgroup.X86_64
