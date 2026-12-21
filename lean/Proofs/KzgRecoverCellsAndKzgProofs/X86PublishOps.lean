import Proofs.KzgRecoverCellsAndKzgProofs.X86ReconstructionPlan
import Proofs.KzgRecoverCellsAndKzgProofs.X86Finish
import Proofs.KzgRecoverCellsAndKzgProofs.RecoveredBuffer
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def call (_adx : Bool) : CellRoutine.Call := Finish.site

def offset : Nat := 1310

def code (_adx : Bool) : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx),3⟩,⟨.lea .q .rsi (fromReg .r13 262144),7⟩,
    ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩,⟨.mov .q (.reg .rcx) (.reg .r14),3⟩,
    ⟨.mov .q (.reg .r8) (.reg .r15),3⟩]

def checked (adx : Bool) :=
  checkSequence (Calls.bytes adx .recover) offset (code adx)

theorem linked (adx : Bool) : checked adx = true := by
  cases adx <;> decide +kernel

theorem member (adx : Bool) : call adx ∈ Calls.calls adx .recover := by
  cases adx <;> decide +kernel

def Grants (c : Context) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code c.adx)

theorem replay {c : Context} (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 offset)
    (image : Installed c s) (grants : Grants c s) :
    Path c s (eventsFor (code c.adx) s) (execute (code c.adx) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset) (ops := code c.adx)
    (linked c.adx) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Publish
