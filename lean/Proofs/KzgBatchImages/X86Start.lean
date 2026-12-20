import Proofs.KzgBatchImages.Entry
import Proofs.KzgBatchImages.X86Decode
import Proofs.Poly1305.X86MacFragments

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace Crypto.Kzg.BatchImages.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state callerStack
  execute_append move loadWord saveWord move_effect load_word_effect save_word_effect)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

def locals : Wrapper → BitVec 64
  | .blob => 104
  | .cell => 200
  | .recover => 40

def subWidth : Wrapper → Nat
  | .cell => 7
  | _ => 4

def copies := [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx,
  move .r14 .r8, move .r15 .r9]

def captureArgs : Wrapper → List Instr
  | .blob => [move .rbx .rdi, move .r14 .r8, move .r15 .r9, loadWord .r13 .rsi 16 4]
  | .cell => copies ++ [loadWord .rax .rbp 16 4, saveWord .rsp 112 .rax 5]
  | .recover => copies

def startCode (w : Wrapper) := callerEnter (locals w) (subWidth w) ++ captureArgs w

theorem start_image :
    (KzgVerifyBlobKzgProofBatch.Image.x86Instructions.take 11).mapM decodeChunk = some (startCode .blob) ∧
    (KzgVerifyBlobKzgProofBatch.Image.x86ADXInstructions.take 11).mapM decodeChunk = some (startCode .blob) ∧
    (KzgVerifyCellKzgProofBatch.Image.x86Instructions.take 15).mapM decodeChunk = some (startCode .cell) ∧
    (KzgVerifyCellKzgProofBatch.Image.x86ADXInstructions.take 15).mapM decodeChunk = some (startCode .cell) ∧
    (KzgRecoverCellsAndKzgProofs.Image.x86Instructions.take 13).mapM decodeChunk = some (startCode .recover) ∧
    (KzgRecoverCellsAndKzgProofs.Image.x86ADXInstructions.take 13).mapM decodeChunk = some (startCode .recover) := by
  decide +kernel

def listCount (s : Cpu) := (pushedMemory s 6).readSize .q (s.regs.get .rsi + 16)

def stackMemory (w : Wrapper) (s : Cpu) :=
  match w with
  | .cell => (pushedMemory s 6).writeSize .q (callerStack s (locals w) + 112) (listCount s)
  | _ => pushedMemory s 6

def guardPC : Wrapper → BitVec 64
  | .blob => 27
  | .cell => 44
  | .recover => 32

def arguments (s t : Cpu) : Wrapper → Prop
  | .blob => t.regs.get .r14 = s.regs.get .r8 ∧ t.regs.get .r15 = s.regs.get .r9 ∧
      t.regs.get .r13 = listCount s
  | .cell => t.regs.get .r15 = s.regs.get .r9 ∧ t.regs.get .rax = listCount s ∧
      t.regs.get .rbp = s.regs.get .rsi ∧ t.regs.get .r12 = s.regs.get .rdx ∧
      t.regs.get .r13 = s.regs.get .rcx ∧ t.regs.get .r14 = s.regs.get .r8
  | .recover => t.regs.get .r13 = s.regs.get .rcx ∧ t.regs.get .rbp = s.regs.get .rsi ∧
      t.regs.get .r12 = s.regs.get .rdx ∧ t.regs.get .r14 = s.regs.get .r8 ∧
      t.regs.get .r15 = s.regs.get .r9

theorem start_effect (w : Wrapper) (s : Cpu) (live : s.ms = none) :
    let t := execute (startCode w) s
    t.ms = none ∧ t.rip = s.rip + guardPC w ∧ t.regs.get .rsp = callerStack s (locals w) ∧
      t.mem = stackMemory w s ∧ t.regs.get .rbx = s.regs.get .rdi ∧ arguments s t w := by
  dsimp only [startCode]
  rw [execute_append, caller_enter_execution _ _ _ live]
  obtain ⟨alive, pc, regs, mem⟩ := entered_caller_state s (locals w) (subWidth w)
  generalize Crypto.Poly1305.X86_64.enteredCaller s (locals w) (subWidth w) = u at alive pc regs mem ⊢
  rw [live] at alive
  cases w <;> simp (config := {decide := true}) [captureArgs, copies, execute, move_effect,
    load_word_effect, save_word_effect, alive, pc, regs, mem, stackMemory, listCount,
    arguments, guardPC, subWidth, BitVec.add_assoc]

#print axioms start_image
#print axioms start_effect
end Crypto.Kzg.BatchImages.X86_64
