import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset (y : Bool) : Nat := if y then 594 else 566
def call (y : Bool) : Call := (offset y + 23,"crypto_kzg_fr_to_bytes",-9184)
def slot (y : Bool) : Val := if y then 24 else 16

def ops (y : Bool) : List Instr :=
  [loadWord .rdi .rsp 80 5,Calculate.shift .rdi 5,Calculate.plus .rdi (slot y),
   loadWord .rsi .rsp 88 5,⟨.bin .add .q (.reg .rsi) (.imm (if y then 80 else 48)),4⟩]

theorem linked (y adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset y) (ops y) = true ∧ call y ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset y) (ops y)) = true := by
    cases adx <;> cases y <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases y <;> decide +kernel⟩

open Calculate (add_step shift plus)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Poly1305.X86_64 (load_word_effect)

def arg0 (y : Bool) (s : Cpu) :=
  (Calculate.index s <<< 5) + s.mem.readSize .q (s.regs.get .rsp + slot y)
def arg1 (y : Bool) (s : Cpu) :=
  s.mem.readSize .q (s.regs.get .rsp + 88#64) + if y then 80#64 else 48#64

theorem effect (y : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops y) s
    t.regs.get .rdi = arg0 y s ∧ t.regs.get .rsi = arg1 y s ∧
    t.rip = s.rip + 23#64 ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem ∧ t.ms = none := by
  simp only [execute,ops,plus,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,scale_step _ .rdi _ (by exact live) (by decide),
    add_step _ .rdi _ _ (by exact live) rfl,load_word_effect _ _ _ _ _ (by exact live),
    add_step _ .rsi _ _ (by exact live) rfl]
  simp (config := {decide := true}) [arg0,arg1,Calculate.index,Regs.get_set_ne,
    Cpu.readOperand,Cpu.readMem,Value.trunc_q,Flags.shiftCount,Ea.addr,Ea.offset,
    fromReg,BitVec.add_assoc,live]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)
open Crypto.ARM64.Imported (DataAccess)

def data (y : Bool) (s : Cpu) : List (List DataAccess) :=
  let sp := s.regs.get .rsp
  [[rd (sp+80)],[],[rd (sp+slot y)],[rd (sp+88)],[]]

def log (y : Bool) (s : Cpu) := record s.rip (ops y) (data y s)
theorem events (y : Bool) (s : Cpu) (live : s.ms = none) :
    eventsFor (ops y) s = log y s := by
  cases y <;> simp only [log,record,data,ops,plus,Bool.false_eq_true,if_false,if_true,
    eventsFor]
  all_goals simp (disch := first | exact live | decide) only [
    load_word_effect,shift,step_shift_reg_nonzero,add_step]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,rd,loadWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,
    BitVec.add_assoc]

theorem same_trace (y : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (ops y) s = eventsFor (ops y) t := by
  rw [events _ s ls,events _ t lt]
  simp only [log,data,stack,pc]

#print axioms events
#print axioms same_trace
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
