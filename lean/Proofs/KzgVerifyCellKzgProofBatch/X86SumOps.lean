import Proofs.KzgVerifyCellKzgProofBatch.X86ClearJourney
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum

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

def call : CellRoutine.Call := ⟨1075,"crypto_kzg_fr_add",-14704⟩

inductive Block where
  | test | lookup | args | restore | back

def offset : Block → Nat
  | .test => 1020
  | .lookup => 1032
  | .args => 1041
  | .restore => 1080
  | .back => 1112

def code : Block → List Instr
  | .test => [loadWord .rax .rsp 104 5,Rows.cmp,⟨.jcc .ae 88,2⟩]
  | .lookup => [loadWord .rsi .rsp 8 5,
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rsi,index := some .rax,scale := .s8}),4⟩]
  | .args => [⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 48)),5⟩,storeQ .rsp .rdi 120 5,
    ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩,⟨.shift .shl .q (.reg .rsi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 40)),5⟩,leaWord .rdx .rsp 128 8]
  | .restore => [loadWord .rdi .rsp 120 5]
  | .back => [Rows.inc,⟨.jmp (.rel (-100#64)),2⟩]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
