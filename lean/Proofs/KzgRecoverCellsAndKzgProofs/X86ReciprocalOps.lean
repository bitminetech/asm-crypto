import Proofs.KzgRecoverCellsAndKzgProofs.X86CosetPlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def call (adx : Bool) : CellRoutine.Call :=
  ⟨1169,"crypto_kzg_batch_inverse",if adx then 12192 else 12304⟩

def offset : Nat := 1148

def code (_adx : Bool) : List Instr :=
  [⟨.lea .q .rdx (fromReg .r13 1310720),7⟩,⟨.lea .q .rdi (fromReg .r13 1048576),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := 295},7⟩]

def checked (adx : Bool) :=
  checkSequence (Calls.bytes adx .recover) (offset) (code adx)

theorem linked (adx : Bool) : checked adx = true := by
  cases adx <;> decide +kernel

theorem member (adx : Bool) : call adx ∈ Calls.calls adx .recover := by
  cases adx <;> decide +kernel

def Grants (c : Context) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code c.adx)

theorem replay {c : Context} (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset))
    (image : Installed c s) (grants : Grants c  s) :
    Path c s (eventsFor (code c.adx) s) (execute (code c.adx) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset) (ops := code c.adx)
    (linked c.adx) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Inverting
