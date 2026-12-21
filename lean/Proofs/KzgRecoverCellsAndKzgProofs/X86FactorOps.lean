import Proofs.KzgRecoverCellsAndKzgProofs.X86FieldNeg
import Proofs.KzgRecoverCellsAndKzgProofs.ShortProduct

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

inductive Step where
  | mul | sub | last | neg

def call (_adx : Bool) : Step → CellRoutine.Call
  | .mul => ⟨683,"crypto_kzg_fr_mul",-18192⟩
  | .sub => ⟨716,"crypto_kzg_fr_sub",-17040⟩
  | .last => ⟨746,"crypto_kzg_fr_mul",-18192⟩
  | .neg => ⟨765,"crypto_kzg_fr_neg",-16928⟩

def offset : Step → Nat
  | .mul => 652
  | .sub => 688
  | .last => 729
  | .neg => 751

def code (_adx : Bool) : Step → List Instr
  | .mul => [⟨.lea .q .rdx (fromReg .r13 1582112),7⟩,loadWord .rdi .rsp 16 5,
    ⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.lea .q .rdi {base := some .r13,index := some .rdi,disp := 1576960},8⟩,
    ⟨.lea .q .rsi (fromReg .r13 1582080),7⟩]
  | .sub => [loadWord .rdi .rsp 16 5,⟨.shift .shl .q (.reg .rdi) (.imm8 5),4⟩,
    ⟨.lea .q .rdx {base := some .r13,index := some .rdi,disp := 1576960},8⟩,
    ⟨.lea .q .rdi (fromReg .rdx (-32#64)),4⟩,⟨.lea .q .rsi (fromReg .r13 1582112),7⟩]
  | .last => [⟨.lea .q .rdi (fromReg .r13 1576960),7⟩,⟨.mov .q (.reg .rsi) (.reg .r12),3⟩,
    ⟨.lea .q .rdx (fromReg .r13 1582112),7⟩]
  | .neg => [⟨.lea .q .rdi (fromReg .r13 1582112),7⟩,⟨.lea .q .rsi (fromReg .r13 1576960),7⟩]

def checked (adx : Bool) (b : Step) :=
  checkSequence (Calls.bytes adx .recover) (offset b) (code adx b)

theorem linked (adx : Bool) (b : Step) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Step) : call adx b ∈ Calls.calls adx .recover := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Step) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code c.adx b)

theorem replay {c : Context} (b : Step) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (eventsFor (code c.adx b) s) (execute (code c.adx b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code c.adx b)
    (linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
