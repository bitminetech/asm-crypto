import Proofs.KzgRecoverCellsAndKzgProofs.X86PublishAfter
import Proofs.KzgRecoverCellsAndKzgProofs.X86Finish
import Proofs.KzgRecoverCellsAndKzgProofs.RecoveredBuffer
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Success

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Publish (After)
open Blocks (returned returnLog)
open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses)

def offset : Nat := 1334
def code (_adx : Bool) := Finish.status

def checked (adx : Bool) :=
  checkSequence (Calls.bytes adx .recover) offset (code adx)

theorem linked (adx : Bool) : checked adx = true := by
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

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu}

def mark (s : Cpu) := execute Finish.status s
def events (s : Cpu) := eventsFor Finish.status s

theorem effect (h : After c l v u s) :
    (mark s).rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore) ∧
    (mark s).regs.get .rsp = (stack u).body ∧ (mark s).mem = s.mem ∧
    (mark s).regs.get .rax = 0 ∧ (mark s).ms = none := by
  simp only [mark,Finish.status,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax _ (show Live s from h.live)]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,h.site,h.top,h.live,
    Blocks.offset,BitVec.add_assoc]
  rfl

theorem same (h : After c l v u s) (k : After c l v w t) :
    events s = events t := by
  simp [events,Finish.status,eventsFor,observes,localAccesses,dataAccesses,Crypto.X86_64.operandAccess,h.site,k.site]

#print axioms linked
#print axioms replay
#print axioms effect
#print axioms same
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Success
