import Proofs.P256PointLoad.OtherCallArguments
import Proofs.X86_64.Memory64

namespace Crypto.P256.PointLoad

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

namespace X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (read64_write64)

def targetOffset (i : Fin 9) : Nat := #[0x1180, 0x1180, 0x1180, 0x1180, 0x1540, 0x1540, 0x15b0, 0x1540, 0x1180][i]
def branchOffset (i : Fin 9) : Nat := argumentOffset i + ((callArguments i).map Instr.len).sum
def linkOffset (i : Fin 9) : Nat := branchOffset i + 5
def displacement (i : Fin 9) : BitVec 64 := BitVec.ofNat 64 (targetOffset i - linkOffset i)
def callInstruction (i : Fin 9) : Instr := ⟨.call (.rel (displacement i)), 5⟩

theorem branch_link : ∀ i : Fin 9, atOffset (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem call_advance : ∀ i : Fin 9,
    BitVec.ofNat 64 (linkOffset i) + displacement i = BitVec.ofNat 64 (targetOffset i) := by decide +kernel

def entered (i : Fin 9) (s : Cpu) : Cpu := step (callInstruction i) (execute (callArguments i) s)

structure EnteredCall (i : Fin 9) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (targetOffset i)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (linkOffset i)
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i))
  target : t.regs.get .rdi = argumentValue s (argumentAddresses i).result
  left : t.regs.get .rsi = argumentValue s (argumentAddresses i).left
  right : t.regs.get .rdx = argumentValue s (argumentAddresses i).right
  constants : t.regs.get .rcx = s.regs.get .r15
  live : t.ms = none

theorem enter_call_effect (i : Fin 9) (base : Val) (s : Cpu) (live : s.ms = none)
    (site : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (canonicalTarget : canonical (base + BitVec.ofNat 64 (targetOffset i)) = true) :
    EnteredCall i base s (entered i s) := by
  let ready := execute (callArguments i) s
  have prep := prepare_arguments i s live
  have readyPC : ready.rip = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show ready.rip = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have returns : ready.rip + 5#64 = base + BitVec.ofNat 64 (linkOffset i) := by
    rw [readyPC, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
    rfl
  have jump : ready.rip + 5#64 + displacement i = base + BitVec.ofNat 64 (targetOffset i) := by
    rw [returns, BitVec.add_assoc, call_advance]
  have shape : entered i s = { ready with
      regs := ready.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (linkOffset i)),
      rip := base + BitVec.ofNat 64 (targetOffset i) } := by
    change step ⟨.call (.rel (displacement i)), 5⟩ ready = _
    rw [step_call_rel _ prep.live (by rwa [jump]), jump, returns, prep.stack, prep.memory]
    rfl
  rw [shape]
  refine ⟨rfl, ?_, ?_, rfl,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans prep.result,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans prep.left,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans prep.right,
    (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rcx)).trans prep.constants, prep.live⟩
  · change (ready.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((ready.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact read64_write64 _ _ _

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.Poly1305.RISCV64 (Op execute)

def targetOffset (i : Fin 9) : Nat := #[0xcb0, 0xcb0, 0xcb0, 0xcb0, 0x1130, 0x1130, 0x1220, 0x1130, 0xcb0][i]
def branchOffset (i : Fin 9) : Nat := argumentOffset i + ((callArguments i).map Op.width).sum
def linkOffset (i : Fin 9) : Nat := branchOffset i + 4
def displacement (i : Fin 9) : Addr := BitVec.ofNat 64 (targetOffset i - branchOffset i)
def callInstruction (i : Fin 9) : Op := .core (.core (.jal 1 (displacement i)))

theorem branch_link : ∀ i : Fin 9, atOffset (branchOffset i) = some (callInstruction i) := by decide +kernel

private theorem call_advance : ∀ i : Fin 9,
    BitVec.ofNat 64 (branchOffset i) + displacement i = BitVec.ofNat 64 (targetOffset i) := by decide +kernel

def entered (i : Fin 9) (s : CPU) : CPU := (callInstruction i).step (execute (callArguments i) s)

structure EnteredCall (i : Fin 9) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (targetOffset i)
  link : t.reg 1 = base + BitVec.ofNat 64 (linkOffset i)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  target : t.reg 10 = argumentValue s (argumentAddresses i).result
  left : t.reg 11 = argumentValue s (argumentAddresses i).left
  right : t.reg 12 = argumentValue s (argumentAddresses i).right
  constants : t.reg 13 = s.reg 27

theorem enter_call_effect (i : Fin 9) (base : Addr) (s : CPU) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    EnteredCall i base s (entered i s) := by
  let prepared := execute (callArguments i) s
  have prep := prepare_arguments i s
  have position : prepared.pc = base + BitVec.ofNat 64 (branchOffset i) := by
    rw [show prepared.pc = _ from prep.pc, site, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  change EnteredCall i base s ((callInstruction i).step prepared)
  constructor
  · change prepared.pc + displacement i = _
    rw [position, BitVec.add_assoc, call_advance]
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 1 = _
    rw [show (prepared.put 1 (prepared.pc + 4#64)).reg 1 = prepared.pc + 4#64 by simp,
      position, BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    rfl
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 2 = _
    simpa (config := {decide := true}) only [reg_put] using prep.stack
  · exact prep.memory
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 10 = _
    simpa (config := {decide := true}) only [reg_put] using prep.result
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 11 = _
    simpa (config := {decide := true}) only [reg_put] using prep.left
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 12 = _
    simpa (config := {decide := true}) only [reg_put] using prep.right
  · change (prepared.put 1 (prepared.pc + 4#64)).reg 13 = _
    simpa (config := {decide := true}) only [reg_put] using prep.constants

end RISCV64
end Crypto.P256.PointLoad
