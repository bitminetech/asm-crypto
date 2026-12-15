import Proofs.Secp256k1LiftX.Plan
import Proofs.Secp256k1LiftX.X86Paths

namespace Crypto.Secp256k1.LiftX.X86_64

set_option maxRecDepth 19000
set_option maxHeartbeats 10500000

private theorem classify : ∀ i : CallIndex, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  decide +kernel

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)

def slotAddress (s : Cpu) (slot : Slot) : BitVec 64 :=
  (match slot.owner with
   | .stack => s.regs.get .rsp
   | .output => s.regs.get .rbx) + BitVec.ofNat 64 slot.offset

def argumentValue (s : Cpu) : Operand → BitVec 64
  | .slot slot => slotAddress s slot
  | .encoding => s.regs.get .r15 + 72#64
  | .seven => s.rip + 5058#64
  | .exponent => s.rip + 5097#64

structure PreparedCall (i : CallIndex) (s t : Cpu) : Prop where
  left : t.regs.get .rdi = slotAddress s (plan i).left
  right : t.regs.get .rsi = argumentValue s (plan i).right
  constants : t.regs.get .rdx = s.regs.get .r15
  result : t.regs.get .rcx = slotAddress s (plan i).result
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  tag : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + BitVec.ofNat 64 (((callArguments i).map Instr.len).sum)
  live : t.ms = none

private def withArgument (s : Cpu) (reg : GPR) (value : Val) (length : Nat) : Cpu :=
  { s with regs := s.regs.set reg value, rip := s.rip + BitVec.ofNat 64 length }

private theorem move_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (moveArgument dst src) s = withArgument s dst (s.regs.get src) 3 := by
  simp [withArgument, moveArgument, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView]

private theorem address_state (s : Cpu) (dst src : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    step (addressArgument dst src off width) s = withArgument s dst (s.regs.get src + off) width := by
  simp [withArgument, addressArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem seven_state (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 0x13b6}, 7⟩ s = withArgument s .rsi (s.rip + 0x13bd#64) 7 := by
  simp [withArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

private theorem exponent_state (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rsi {ripRel := true, disp := 0x13dd}, 7⟩ s = withArgument s .rsi (s.rip + 0x13e4#64) 7 := by
  simp [withArgument, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, BitVec.add_assoc]

theorem prepare_arguments (i : CallIndex) (s : Cpu) (live : s.ms = none) :
    PreparedCall i s (execute (callArguments i) s) := by
  rcases classify i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [callArguments, execute, List.foldl_cons, List.foldl_nil, move_state, address_state,
      seven_state, exponent_state, withArgument, live, Regs.get_set_ne, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    constructor <;> simp (config := {decide := true}) [plan, slotAddress, Slot.owner, Slot.offset, argumentValue, withArgument, live,
      Regs.get_set_ne, BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.X86_64
