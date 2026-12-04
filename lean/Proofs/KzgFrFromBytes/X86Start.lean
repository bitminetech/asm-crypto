import Proofs.KzgFrFromBytes.X86Decision
import Proofs.KzgFrFromDigest.X86Prepared

namespace Crypto.Kzg.FrFromBytes.X86_64

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move)
open Crypto.Kzg.FrFromDigest.X86_64 (framed framed_effect framed_reg framed_memory framed_pc framed_stack prologue
  afterWords words_memory words_pc words_stack words_live InputFrame word_effect stagedWord literalMemory locals)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (byteView)

def savedDestination (s : Cpu) : Cpu :=
  let u := framed s
  {u with regs := u.regs.set .rbx (s.regs.get .rdi), rip := u.rip + 3#64}

def loaded (s : Cpu) : Cpu := afterWords (savedDestination s)

theorem save_destination (s : Cpu) (live : s.ms = none) :
    step (move .rbx .rdi) (framed s) = savedDestination s := by
  have liveF : (framed s).ms = none := live
  have dst := framed_reg s .rdi (by decide)
  simp [move, step, Cpu.stopped, liveF, Op.lockIllegal, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
    savedDestination, dst]

set_option maxRecDepth 15000 in
theorem input_effect (s : Cpu) (live : s.ms = none) : execute loadPrefix s = loaded s := by
  have liveF : (savedDestination s).ms = none := live
  rw [loadPrefix, execute_append, execute_append, execute_append, execute_append, execute_append,
    framed_effect s live]
  change execute _ (execute _ (execute _ (execute _ (step (move .rbx .rdi) (framed s))))) = _
  rw [save_destination s live]
  simp only [word_effect, stagedWord, liveF, loaded, afterWords]

theorem loaded_pc (s : Cpu) : (loaded s).rip = s.rip + 63#64 := by
  unfold loaded
  rw [words_pc]
  change (framed s).rip + 3#64 + 46#64 = _
  rw [framed_pc, BitVec.add_assoc, BitVec.add_assoc]; rfl

theorem loaded_stack (s : Cpu) : (loaded s).regs.get .rsp = locals s := by
  rw [loaded, words_stack, savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
  exact framed_stack s

theorem loaded_live (s : Cpu) (live : s.ms = none) : (loaded s).ms = none :=
  (words_live _).trans live

theorem loaded_output (s : Cpu) : (loaded s).regs.get .rbx = s.regs.get .rdi := by
  simp [loaded, afterWords, stagedWord, savedDestination, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]

theorem loaded_memory (s : Cpu) (frame : InputFrame (savedDestination s)) :
    (loaded s).mem = literalMemory (pushedMemory s 6) (locals s)
      (FrFromDigest.digestWords (byteView (pushedMemory s 6)) (s.regs.get .rsi)) := by
  rw [loaded, words_memory _ frame]
  have source : (savedDestination s).regs.get .rsi = s.regs.get .rsi := by
    unfold savedDestination
    rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi)]
    exact framed_reg s .rsi (by decide)
  have stack : (savedDestination s).regs.get .rsp = locals s := (words_stack _).symm.trans (loaded_stack s)
  have memory : (savedDestination s).mem = pushedMemory s 6 := framed_memory s
  rw [source, stack, memory]

end Crypto.Kzg.FrFromBytes.X86_64
