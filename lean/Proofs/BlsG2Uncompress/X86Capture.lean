import Proofs.BlsG2Uncompress.X86Layout

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state execute_append move_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

structure Captured (s t : Cpu) : Prop where
  input : t.regs.get .rbx = s.regs.get .rdi
  output : t.regs.get .rbp = s.regs.get .rsi
  stack : t.regs.get .rsp = s.regs.get .rsp - 456#64
  memory : t.mem = pushedMemory s 6
  live : t.ms = none
  pc : t.rip = s.rip + 23#64

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture, execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, atMoves, registers, memory⟩ := entered_caller_state s 408#64 7
  constructor <;>
    simp (config := {decide := true}) [execute, move_effect, alive, live, atMoves, registers, memory,
      Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub, BitVec.add_assoc]

structure HeaderRead (s t : Cpu) : Prop where
  header : t.regs.get .r12 = (s.mem.readSize .b (s.regs.get .rbx)) &&& 255#64
  registers : t.regs = s.regs.set .r12 ((s.mem.readSize .b (s.regs.get .rbx)) &&& 255#64)
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + 4#64

theorem read_header (s : Cpu) (live : s.ms = none) :
    HeaderRead s (step readHeader s) := by
  constructor <;> simp [readHeader, step, Cpu.stopped, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, fromReg, Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc, Value.zext, Size.mask, live,
    Regs.get_set_same, BitVec.and_assoc,
    show (255#64 &&& 4294967295#64) = 255#64 from rfl]

#print axioms capture_effect
#print axioms read_header

end Crypto.BlsG2Uncompress.X86_64
