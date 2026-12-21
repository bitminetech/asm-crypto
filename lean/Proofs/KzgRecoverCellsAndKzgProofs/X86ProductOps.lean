import Proofs.KzgRecoverCellsAndKzgProofs.X86SpectralPlan
import Proofs.KzgRecoverCellsAndKzgProofs.PointwiseWrite

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products

open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def call (_adx : Bool) : Stage → CellRoutine.Call
  | .times => ⟨967,"crypto_kzg_fr_mul",-18192⟩
  | .quotient => ⟨1215,"crypto_kzg_fr_mul",-18192⟩

def offset : Stage → Nat
  | .times => 935
  | .quotient => 1183

def code (_adx : Bool) : Stage → List Instr
  | .times => [loadWord .rax .rsp 8 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    ⟨.lea .q .rdi {base := some .r13,index := some .rax,disp := 1048576},8⟩,
    ⟨.lea .q .rsi {base := some .r13,index := some .rax,disp := 262144},8⟩,
    ⟨.lea .q .rdx (fromReg .r13 1582112),7⟩]
  | .quotient => [loadWord .rax .rsp 8 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    ⟨.lea .q .rdi {base := some .r13,index := some .rax,disp := 262144},8⟩,
    ⟨.lea .q .rsi {base := some .r13,index := some .rax,disp := 1310720},8⟩,
    ⟨.lea .q .rdx (fromReg .r13 1582112),7⟩]

def checked (adx : Bool) (b : Stage) :=
  checkSequence (Calls.bytes adx .recover) (offset b) (code adx b)

theorem linked (adx : Bool) (b : Stage) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Stage) : call adx b ∈ Calls.calls adx .recover := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Stage) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code c.adx b)

theorem replay {c : Context} (b : Stage) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (eventsFor (code c.adx b) s) (execute (code c.adx b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code c.adx b)
    (linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
