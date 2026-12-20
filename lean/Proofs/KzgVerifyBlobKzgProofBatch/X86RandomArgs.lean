import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset (reduce : Bool) : Nat := if reduce then 687 else 672
def size (reduce : Bool) : Nat := if reduce then 12 else 10
def call (reduce adx : Bool) : Call :=
  if reduce then (699,"crypto_kzg_fr_from_digest",-9456)
  else (682,"crypto_sha256",if adx then 20208 else 20320)

def ops (reduce : Bool) : List Instr :=
  if reduce then [leaWord .rsi .r14 524288 7,loadWord .rdi .rsp 88 5]
  else [loadWord .rdi .rsp 56 5,loadWord .rsi .rsp 88 5]

theorem linked (reduce adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset reduce) (ops reduce) = true ∧ call reduce adx ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset reduce) (ops reduce)) = true := by
    cases adx <;> cases reduce <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases reduce <;> decide +kernel⟩

open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

def arg0 (reduce : Bool) (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + if reduce then 88#64 else 56#64)
def arg1 (reduce : Bool) (s : Cpu) :=
  if reduce then s.regs.get .r14 + 524288#64 else s.mem.readSize .q (s.regs.get .rsp + 88#64)

theorem effect (reduce : Bool) (s : Cpu) (live : s.ms = none) :
    let t := execute (ops reduce) s
    t.regs.get .rdi = arg0 reduce s ∧ t.regs.get .rsi = arg1 reduce s ∧
    t.rip = s.rip + BitVec.ofNat 64 (size reduce) ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.mem = s.mem ∧ t.ms = none := by
  cases reduce <;> simp only [execute,ops,List.foldl_cons,List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  all_goals simp (disch := first | exact live | decide) only [load_word_effect,lea_word_effect]
  all_goals simp (config := {decide := true}) [arg0,arg1,size,Regs.get_set_ne,
    BitVec.add_assoc,live]

open Crypto.Kzg.CellChallenge.X86_64 (eventsFor observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

theorem same_trace (reduce : Bool) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    eventsFor (ops reduce) s = eventsFor (ops reduce) t := by
  cases reduce <;> simp only [ops,Bool.false_eq_true,if_false,if_true,eventsFor]
  all_goals simp (disch := first | exact ls | exact lt | decide) only [load_word_effect,lea_word_effect]
  all_goals simp (config := {decide := true}) [observes,localAccesses,dataAccesses,loadWord,leaWord,
    operandAccess,Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes,pc,stack]

#print axioms same_trace
#print axioms linked
#print axioms effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.RandomArgs
