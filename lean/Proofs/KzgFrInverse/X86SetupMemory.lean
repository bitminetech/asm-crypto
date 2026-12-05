import Proofs.KzgFrInverse.X86SetupEffects
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (HmacRoutine enteredFrame pushedMemory frame_saved_memory)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (copiedMemory copied_words_memory)

theorem saved_inverse (s : Cpu) : (framed s).mem = pushedMemory s 6 :=
  frame_saved_memory HmacRoutine.entry s

theorem saved_power (s : Cpu) : (afterPowerFrame s).mem = pushedMemory s 6 :=
  frame_saved_memory HmacRoutine.entry s

theorem inserted_memory (s : Cpu) :
    (insertedLiteral s).mem = copiedMemory 4 s.mem (s.regs.get .rcx) (s.regs.get .rdx) := by
  simp (config := {decide := true}) only [insertedLiteral, literalCopyState, copiedMemory,
    Regs.get_set_ne, BitVec.add_assoc]
  have source : s.regs.get .rcx + (0 : Val) = s.regs.get .rcx := BitVec.add_zero _
  have destination : s.regs.get .rdx + (0 : Val) = s.regs.get .rdx := BitVec.add_zero _
  rw [source, destination]
  rfl

theorem initialized_words (s : Cpu) (srcValid : (copyRegion (s.regs.get .rcx) 4).Valid)
    (dstValid : (copyRegion (s.regs.get .rdx) 4).Valid)
    (separate : (copyRegion (s.regs.get .rcx) 4).Disjoint (copyRegion (s.regs.get .rdx) 4)) :
    byteView (insertedLiteral s).mem = writeWords (byteView s.mem) (s.regs.get .rdx)
      (fun i => (byteView s.mem).read64 (s.regs.get .rcx + BitVec.ofNat 64 (8 * i))) 4 := by
  rw [inserted_memory]
  exact copied_words_memory 4 s.mem _ _ srcValid dstValid separate

theorem inserted_regs (s : Cpu) (reg : GPR) (different : GPR.rax ≠ reg) :
    (insertedLiteral s).regs.get reg = s.regs.get reg := by
  simp only [insertedLiteral, literalCopyState, Regs.get_set_ne _ _ _ _ different]

theorem inserted_live (s : Cpu) : (insertedLiteral s).ms = s.ms := rfl

theorem inserted_pc (s : Cpu) : (insertedLiteral s).rip = s.rip + 30#64 := by
  simp only [insertedLiteral, literalCopyState, BitVec.add_assoc]
  rfl

end Crypto.Kzg.FrInverse.X86_64
