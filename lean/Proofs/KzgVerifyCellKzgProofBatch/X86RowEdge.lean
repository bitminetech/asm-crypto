import Proofs.KzgVerifyCellKzgProofBatch.X86RowReturn
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Edge

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord)
open Native (checkSequence replay_sequence eventsFor)

inductive Kind where
  | reject (proof : Bool)
  | beginLoop (proof : Bool)

def offset : Kind → Nat
  | .reject proof => next (if proof then .proofs else .commitments) false
  | .beginLoop proof => (site (if proof then .cells else .commitments)).stop

def code : Kind → List Instr
  | .reject false => [⟨.mov .d (.reg .rax) (.imm 13),5⟩,⟨.jmp (.rel (-39#64)),2⟩]
  | .reject true => [⟨.mov .d (.reg .rax) (.imm 14),5⟩,⟨.jmp (.rel (-46#64)),2⟩]
  | .beginLoop _ => reset

def checked (adx : Bool) (b : Kind) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Kind) : checked adx b = true := by
  cases b <;> cases ‹Bool› <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Kind) (s : Cpu) :=
  Native.Rights c.auth s (code b)

theorem replay {c : Context} (b : Kind) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows.Edge
