import Proofs.KzgVerifyCellKzgProofBatch.PacketTail
import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleKeep
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing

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
  | flip | subtract | sum | twist | check

def call (adx : Bool) : Child → CellRoutine.Call
  | .flip => ⟨2218,"crypto_bls_g1_neg",-59568⟩
  | .subtract => ⟨2246,"crypto_bls_g1_add",-63456⟩
  | .sum => ⟨2274,"crypto_bls_g1_add",-63456⟩
  | .twist => ⟨2294,"crypto_bls_g2_neg",if adx then 13568 else 13680⟩
  | .check => ⟨2317,"crypto_bls_pairing_check",-20720⟩

inductive Block where
  | count | first | flip | subtract | sum | twist | check

def offset : Block → Nat
  | .count => 1828
  | .first => 1843
  | .flip => 2203
  | .subtract => 2223
  | .sum => 2251
  | .twist => 2279
  | .check => 2299

def code : Block → List Instr
  | .count => [leaWord .r12 .r15 268992 7,⟨.mov .q (.mem (fromReg .r12 0)) (.imm 2),8⟩]
  | .first => [leaWord .rsi .r15 268416 7,leaWord .rdi .r12 8 5,⟨.bin .xor .d (.reg .r9) (.reg .r9),3⟩]
  | .flip => [leaWord .rdi .r15 268704 7,leaWord .rsi .r12 584 8]
  | .subtract => [leaWord .rdi .r15 268560 7,leaWord .rsi .r12 584 8,leaWord .rdx .r12 728 8]
  | .sum => [leaWord .rdi .r12 728 8,leaWord .rsi .r15 268848 7,leaWord .rdx .r12 440 8]
  | .twist => [leaWord .rsi .r12 584 8,leaWord .rdi .rbx 1179648 7]
  | .check => [⟨.mov .q (.reg .rdi) (.reg .r12),3⟩,leaWord .rsi .r15 269864 7,loadWord .rdx .rsp 256 8]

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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
