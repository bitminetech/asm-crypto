import Proofs.BlsG1Uncompress.X86StandardMultiplyCall
import Proofs.BlsG1Uncompress.X86ADXMultiplyComposed

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

structure MultiplyEntered (initial entry : Cpu) (callee resume left right out : Val) : Prop where
  pc : entry.rip = callee
  live : entry.ms = none
  operandA : entry.regs.get .rdi = initial.regs.get .rsp + left
  operandB : entry.regs.get .rsi = initial.regs.get .rsp + right
  output : entry.regs.get .rdx = initial.regs.get .rsp + out
  rbp : entry.regs.get .rbp = initial.regs.get .rbp
  r12 : entry.regs.get .r12 = initial.regs.get .r12
  stack : entry.regs.get .rsp = initial.regs.get .rsp - 8#64
  memory : entry.mem = initial.mem.writeSize .q (initial.regs.get .rsp - 8#64) resume

private theorem multiply_entered {initial ready entry : Cpu} {callee resume left right out length : Val}
    (prepared : ProductPrepared initial ready left right out length)
    (called : entry = { ready with
      regs := ready.regs.set .rsp (ready.regs.get .rsp - 8#64),
      mem := ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) resume, rip := callee}) :
    MultiplyEntered initial entry callee resume left right out := by
  rw [called]
  constructor <;> simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne,
    prepared.left, prepared.right, prepared.output, prepared.rbp, prepared.r12, prepared.stack, prepared.memory, prepared.live]

theorem standard_square_entry {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x198#64) (live : s.ms = none)
    (target : canonical (standardMultiplyAt base) = true) :
    MultiplyEntered s (step (StandardMultiplySite.square.call) (execute standardSquareArgs s))
      (standardMultiplyAt base) (base + 0x1ad#64) 0 0 144 := by
  have prep := standard_square_prepared s live
  have atCall : (execute standardSquareArgs s).rip = base + BitVec.ofNat 64 StandardMultiplySite.square.offset := by
    rw [prep.pc, pc, BitVec.add_assoc]; rfl
  exact multiply_entered prep (standard_multiply_call_effect _ .square atCall prep.live target)

theorem standard_cube_entry {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x1ad#64) (live : s.ms = none)
    (target : canonical (standardMultiplyAt base) = true) :
    MultiplyEntered s (step (StandardMultiplySite.cube.call) (execute standardCubeArgs s))
      (standardMultiplyAt base) (base + 0x1c6#64) 144 0 48 := by
  have prep := standard_cube_prepared s live
  have atCall : (execute standardCubeArgs s).rip = base + BitVec.ofNat 64 StandardMultiplySite.cube.offset := by
    rw [prep.pc, pc, BitVec.add_assoc]; rfl
  exact multiply_entered prep (standard_multiply_call_effect _ .cube atCall prep.live target)

theorem adx_square_entry {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x198#64) (live : s.ms = none)
    (target : canonical (adxMultiplyAt base) = true) :
    MultiplyEntered s (step (ADXMultiplySite.square.call) (execute standardSquareArgs s))
      (adxMultiplyAt base) (base + 0x1ad#64) 0 0 144 := by
  have prep := standard_square_prepared s live
  have atCall : (execute standardSquareArgs s).rip = base + BitVec.ofNat 64 ADXMultiplySite.square.offset := by
    rw [prep.pc, pc, BitVec.add_assoc]; rfl
  exact multiply_entered prep (adx_multiply_call_effect _ .square atCall prep.live target)

theorem adx_cube_entry {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x1ad#64) (live : s.ms = none)
    (target : canonical (adxMultiplyAt base) = true) :
    MultiplyEntered s (step (ADXMultiplySite.cube.call) (execute standardCubeArgs s))
      (adxMultiplyAt base) (base + 0x1c6#64) 144 0 48 := by
  have prep := standard_cube_prepared s live
  have atCall : (execute standardCubeArgs s).rip = base + BitVec.ofNat 64 ADXMultiplySite.cube.offset := by
    rw [prep.pc, pc, BitVec.add_assoc]; rfl
  exact multiply_entered prep (adx_multiply_call_effect _ .cube atCall prep.live target)

end Crypto.BlsG1Uncompress.X86_64
