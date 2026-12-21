import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionPair
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift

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

inductive Block where
  | init | test | lookup | args | copy | back

def offset : Block → Nat
  | .init => 1229
  | .test => 1231
  | .lookup => 1238
  | .args => 1242
  | .copy => 1261
  | .back => 1291

def code : Block → List Instr
  | .init => [⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩]
  | .test => [⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 112)),5⟩,⟨.jcc .ae 59,2⟩]
  | .lookup => [⟨.mov .q (.reg .rsi) (.mem {base := some .r12,index := some .rcx,scale := .s8}),4⟩]
  | .args => [⟨.shift .shl .q (.reg .rsi) (.imm8 11),4⟩,
    ⟨.bin .add .q (.reg .rsi) (.reg .r15),3⟩,⟨.mov .q (.reg .rdi) (.reg .rcx),3⟩,
    ⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 56)),5⟩]
  | .copy => [loadWord .rax .rsi 0 3,storeQ .rdi .rax 0 3,
    loadWord .rax .rsi 8 4,storeQ .rdi .rax 8 4,
    loadWord .rax .rsi 16 4,storeQ .rdi .rax 16 4,
    loadWord .rax .rsi 24 4,storeQ .rdi .rax 24 4]
  | .back => [⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩,⟨.jmp (.rel (-66#64)),2⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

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
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
