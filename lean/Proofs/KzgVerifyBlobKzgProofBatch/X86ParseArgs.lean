import Proofs.KzgVerifyBlobKzgProofBatch.X86PointCall
import Proofs.KzgVerifyBlobKzgProof.X86Args

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord step_add_operand)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def scale : Instr := ⟨.shift .shl .q (.reg .rdi) (.imm8 17),4⟩
def ops : List Instr :=
  [⟨.mov .q (.reg .rdx) (.reg .r14),3⟩,loadWord .rdi .rsp 80 5,scale,
    ⟨.bin .add .q (.reg .rdi) (.reg .rbp),3⟩,⟨.lea .q .rsi {ripRel := true, disp := 7998},7⟩]
def call : Call := (274,"crypto_kzg_blob_to_poly",-7968)

theorem linked (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    PointArgs.checkSequence (Calls.bytes adx p) 252 (ops.take 2) = true ∧
    decodeAt decodeChunk (Calls.bytes adx p) 260 = some scale ∧
    PointArgs.checkSequence (Calls.bytes adx p) 264 (ops.drop 3) = true ∧ call ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q => decide (
      PointArgs.checkSequence (Calls.bytes adx q) 252 (ops.take 2) = true ∧
      decodeAt decodeChunk (Calls.bytes adx q) 260 = some scale ∧
      PointArgs.checkSequence (Calls.bytes adx q) 264 (ops.drop 3) = true)) = true := by
    cases adx <;> decide +kernel
  obtain ⟨a,b,c⟩ := of_decide_eq_true (List.all_eq_true.mp all p placed)
  exact ⟨a,b,c,by cases adx <;> decide +kernel⟩

def index (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 80#64)

theorem effect (s : Cpu) (live : s.ms = none) :
    let t := execute ops s
    t.regs.get .rdi = (index s <<< 17) + s.regs.get .rbp ∧ t.regs.get .rsi = s.rip + 8020#64 ∧
    t.regs.get .rdx = s.regs.get .r14 ∧ t.rip = s.rip + 22#64 ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.ms = none := by
  simp only [execute,ops,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_reg _ _ _ live,Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ (by exact live),
    scale,step_shift_reg_nonzero _ _ _ _ (by exact live) (by decide),
    step_add_operand _ _ _ _ (by exact live) rfl,step_lea _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [index,Cpu.getReg,Cpu.readOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Regs.get_set_ne,Value.writeView_q,Value.trunc_q,
    Crypto.Poly1305.addWord,Flags.shiftCount,Ea.offset,BitVec.add_assoc,live]
  rfl

theorem same_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor ops s = eventsFor ops t := by
  simp only [ops,eventsFor]
  rw [step_mov_reg_reg _ _ _ ls,step_mov_reg_reg _ _ _ lt,
    Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ (by exact ls),
    Crypto.Poly1305.X86_64.load_word_effect _ _ _ _ _ (by exact lt),
    scale,step_shift_reg_nonzero _ _ _ _ (by exact ls) (by decide),
    step_shift_reg_nonzero _ _ _ _ (by exact lt) (by decide),
    step_add_operand _ _ _ _ (by exact ls) rfl,step_add_operand _ _ _ _ (by exact lt) rfl]
  simp (config := {decide := true}) [observes,loadWord,localAccesses,dataAccesses,operandAccess,
    Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne,pc,stack,fromReg,Ea.addr,Ea.offset]

#print axioms linked
#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
