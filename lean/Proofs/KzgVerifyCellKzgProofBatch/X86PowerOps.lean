import Proofs.KzgVerifyCellKzgProofBatch.X86PowerStart
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Native (checkSequence replay_sequence eventsFor)

abbrev Path (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (Native.family (Calls.bytes c.adx .verify) c.base) c.auth

def call : CellRoutine.Call := ⟨911,"crypto_kzg_fr_mul",-15744⟩

inductive Block where
  | status | empty | seed | test | args | back

def offset : Block → Nat
  | .status => 805
  | .empty => 814
  | .seed => 822
  | .test => 876
  | .args => 888
  | .back => 916

def code : Block → List Instr
  | .status => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 1513,6⟩]
  | .empty => [⟨.bin .cmp .q (.mem (fromReg .rsp 112)) (.imm 0),6⟩,⟨.jcc .e 102,2⟩]
  | .seed => [loadWord .rsi .rsp 40 5,⟨.lea .q .rcx {ripRel := true,disp := 6582},7⟩,
    leaWord .rdx .rsi 0 3,loadWord .rax .rcx 0 3,storeQ .rdx .rax 0 3,
    loadWord .rax .rcx 8 4,storeQ .rdx .rax 8 4,
    loadWord .rax .rcx 16 4,storeQ .rdx .rax 16 4,
    loadWord .rax .rcx 24 4,storeQ .rdx .rax 24 4,
    ⟨.mov .q (.mem (fromReg .rsp 104)) (.imm 1),9⟩]
  | .test => [loadWord .rax .rsp 104 5,Rows.cmp,⟨.jcc .ae 36,2⟩]
  | .args => [⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,loadWord .rdx .rsp 40 5,
    ⟨.bin .add .q (.reg .rdx) (.reg .rax),3⟩,leaWord .rdi .rdx (-32#64) 4,leaWord .rsi .r15 262144 7]
  | .back => [Rows.inc,⟨.jmp (.rel (-48#64)),2⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) : call ∈ Calls.calls adx .verify := by
  cases adx <;> decide +kernel

def Grants (c : Context) (b : Block) (s : Cpu) :=
  Native.Rights c.auth s (code b)

theorem replay {c : Context} (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
