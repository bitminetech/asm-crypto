import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationWeighted
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion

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

inductive Step where
  | roots | reverse

def call (adx : Bool) : Step → CellRoutine.Call
  | .roots => ⟨1202,"crypto_kzg_roots_of_unity",-13456⟩
  | .reverse => ⟨1224,"crypto_kzg_bit_reversal",if adx then 15120 else 15232⟩

def offset : Step → Nat
  | .roots => 1189
  | .reverse => 1207

def code (adx : Bool) : Step → List Instr
  | .roots => [⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,⟨.mov .q (.reg .rsi) (.reg .rdi),3⟩,
    ⟨.lea .q .rdi {ripRel := true,disp := 2710},7⟩]
  | .reverse => [⟨.mov .q (.reg .rdi) (.reg .r15),3⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 14079 else 14191},7⟩,
    ⟨.lea .q .rdx {ripRel := true,disp := if adx then 14080 else 14192},7⟩]

def checked (adx : Bool) (b : Step) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code adx b)

theorem linked (adx : Bool) (b : Step) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Step) : call adx b ∈ Calls.calls adx .verify := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Step) (s : Cpu) :=
  Native.Rights c.auth s (code c.adx b)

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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Expansion
