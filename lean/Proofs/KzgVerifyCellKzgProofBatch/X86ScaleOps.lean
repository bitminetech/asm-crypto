import Proofs.KzgVerifyCellKzgProofBatch.ScaleAdvance
import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationRetain
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale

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
  | pow | mul

def call (_adx : Bool) : Child → CellRoutine.Call
  | .pow => ⟨1709,"crypto_kzg_fr_pow",-14384⟩
  | .mul => ⟨1746,"crypto_kzg_fr_mul",-15744⟩

inductive Block where
  | init | test | power | mul | back

def offset : Block → Nat
  | .init => 1618
  | .test => 1671
  | .power => 1683
  | .mul => 1714
  | .back => 1751

def code : Block → List Instr
  | .init => [⟨.mov .q (.mem (fromReg .r15 262208)) (.imm 64),11⟩,
    ⟨.mov .q (.mem (fromReg .r15 262216)) (.imm 0),11⟩,
    ⟨.mov .q (.mem (fromReg .r15 262224)) (.imm 0),11⟩,
    ⟨.mov .q (.mem (fromReg .r15 262232)) (.imm 0),11⟩,
    ⟨.mov .q (.mem (fromReg .rsp 104)) (.imm 0),9⟩]
  | .test => [loadWord .rax .rsp 104 5,Rows.cmp,⟨.jcc .ae 76,2⟩]
  | .power => [leaWord .rdx .r15 262176 7,⟨.mov .q (.reg .rdi) (.reg .rax),3⟩,
    ⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.bin .add .q (.reg .rdi) (.mem (fromReg .rsp 56)),5⟩,leaWord .rsi .r15 262208 7]
  | .mul => [loadWord .rax .rsp 104 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    loadWord .rdx .rsp 64 5,⟨.bin .add .q (.reg .rdx) (.reg .rax),3⟩,
    loadWord .rdi .rsp 40 5,⟨.bin .add .q (.reg .rdi) (.reg .rax),3⟩,leaWord .rsi .r15 262176 7]
  | .back => [Rows.inc,⟨.jmp (.rel (-88#64)),2⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Child) : call adx b ∈ Calls.calls adx .verify := by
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
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
