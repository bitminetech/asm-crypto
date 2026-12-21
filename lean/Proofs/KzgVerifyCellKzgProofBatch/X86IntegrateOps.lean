import Proofs.KzgVerifyCellKzgProofBatch.InterpolationStep
import Proofs.KzgVerifyCellKzgProofBatch.X86InterpolationRun
import Proofs.KzgVerifyCellKzgProofBatch.X86ResetPair
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate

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

inductive Child where
  | interpolate | mul | add

def call (adx : Bool) : Child → CellRoutine.Call
  | .interpolate => ⟨1377,"crypto_kzg_interpolate",if adx then 15680 else 15792⟩
  | .mul => ⟨1430,"crypto_kzg_fr_mul",-15744⟩
  | .add => ⟨1473,"crypto_kzg_fr_add",-14704⟩

inductive Block where
  | test | args | init | product | total | restore | next | back

def offset : Block → Nat
  | .test => 1322
  | .args => 1338
  | .init => 1382
  | .product => 1391
  | .total => 1435
  | .restore => 1478
  | .next => 1510
  | .back => 1534

def code : Block → List Instr
  | .test => [loadWord .rax .rsp 104 5,Rows.cmp,⟨.jcc .ae 207,6⟩]
  | .args => [⟨.mov .q (.reg .rsi) (.reg .rax),3⟩,⟨.shift .shl .q (.reg .rsi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 56)),5⟩,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩,
    ⟨.shift .shl .q (.reg .rdi) (.imm8 11),4⟩,⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 32)),5⟩,
    storeQ .rsp .rdi 192 8,leaWord .rdx .r15 266336 7]
  | .init => [⟨.mov .q (.mem (fromReg .rsp 96)) (.imm 0),9⟩]
  | .product => [loadWord .rdi .rsp 96 5,⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 192)),8⟩,loadWord .rsi .rsp 104 5,
    ⟨.shift .shl .q (.reg .rsi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 40)),5⟩,leaWord .rdx .rsp 160 8]
  | .total => [loadWord .rax .rsp 96 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    ⟨.lea .q .rdi {base := some .r15,index := some .rax,disp := 262240},8⟩,
    storeQ .rsp .rdi 120 5,leaWord .rsi .rsp 160 8,leaWord .rdx .rsp 128 8]
  | .restore => [loadWord .rdi .rsp 120 5]
  | .next => [loadWord .rax .rsp 96 5,⟨.bin .add .q (.reg .rax) (.imm 1),4⟩,
    storeQ .rsp .rax 96 5,⟨.bin .cmp .q (.reg .rax) (.imm 64),4⟩,⟨.jcc .b (-143#64),6⟩]
  | .back => [Rows.inc,⟨.jmp (.rel (-223#64)),5⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Child) : call adx b ∈ Calls.calls adx .verify := by
  cases b <;> cases adx <;> decide +kernel

theorem vectors (adx : Bool) :
    Sum.VectorCopy.checked (Calls.bytes adx .verify) 1483 Sum.VectorCopy.moves = true := by
  cases adx <;> decide +kernel

#print axioms vectors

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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
