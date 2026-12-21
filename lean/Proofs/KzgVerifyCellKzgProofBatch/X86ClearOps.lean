import Proofs.KzgVerifyCellKzgProofBatch.X86ClearLoop
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Native (checkSequence replay_sequence eventsFor)

abbrev PrefixPath (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (Native.family (Calls.bytes c.adx .verify) c.base) c.auth

inductive Block where
  | setup | index

def offset : Block → Nat
  | .setup => 993
  | .index => 1011

def code : Block → List Instr
  | .setup => [loadWord .rdi .rsp 48 5,loadWord .rcx .rsp 88 5,
    ⟨.shift .shl .q (.reg .rcx) (.imm8 5),4⟩,⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
  | .index => [⟨.mov .q (.mem (fromReg .rsp 104)) (.imm 0),9⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem blocks_linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Block) (s : Cpu) :=
  Native.Rights c.auth s (code b)

theorem blocks_replay {c : Context} (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    PrefixPath c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (blocks_linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms blocks_linked
#print axioms blocks_replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
