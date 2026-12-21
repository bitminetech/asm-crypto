import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeSequence
import Proofs.KzgCellChallenge.X86Prefix

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge

open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)

abbrev Path (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (family (Calls.bytes c.adx .verify) c.base) c.auth

def header := [
  loadWord .rax .rsp 88 5,storeQ .r15 .rax 274472 7,
  loadWord .rax .rsp 0 4,storeQ .r15 .rax 274480 7,
  loadWord .rax .rsp 112 5,storeQ .r15 .rax 274488 7,
  loadWord .rax .rsp 8 5,storeQ .r15 .rax 274496 7,
  storeQ .r15 .r12 274504 7,storeQ .r15 .r13 274512 7,storeQ .r15 .r14 274520 7]

def setup := [leaWord .rdi .r15 274472 7,loadWord .rsi .rsp 72 5,leaWord .rdx .r15 262144 7]

def size : List Instr := [
  multiply keys,multiply rows,
  ⟨.lea .q .rax {base := some .rax,index := some .rcx,disp := 112},5⟩,
  storeQ .rsi .rax 0 3]

def ops := header ++ setup ++ size
def checked (adx : Bool) := checkSequence (Calls.bytes adx .verify) 693 ops

theorem linked (adx : Bool) : checked adx = true := by
  cases adx <;> decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : Cpu}
    {p : Table.Prefix} {ys ps} (h : Proofs.Completed c l v s p ys ps t) (grants : Rights c.auth t ops) :
    Path c t (eventsFor ops t) (execute ops t) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := 693) (ops := ops)
    (linked c.adx) h.pc c.text h.image grants
  rwa [events] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
