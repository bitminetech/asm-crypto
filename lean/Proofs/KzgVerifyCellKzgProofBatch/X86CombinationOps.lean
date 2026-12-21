import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearArgs
import Proofs.KzgVerifyCellKzgProofBatch.X86ProofInputs
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination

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

open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange)

def offset : Linear → Nat
  | .proofs => 924
  | .commitments => 1120
  | .interpolant => 1545
  | .scaled => 1759

def call : Linear → CellRoutine.Call
  | .proofs => ⟨988,"crypto_kzg_g1_lincomb",-10816⟩
  | .commitments => ⟨1184,"crypto_kzg_g1_lincomb",-10816⟩
  | .interpolant => ⟨1613,"crypto_kzg_g1_lincomb",-10816⟩
  | .scaled => ⟨1823,"crypto_kzg_g1_lincomb",-10816⟩

def fetch (b : Linear) : List Instr := [leaWord .rdi .r15 (BitVec.ofNat 64 b.result) 7] ++
  (match b with
  | .interpolant => [leaWord .rsi .rbx 589824 7,leaWord .rdx .r15 262240 7,
      ⟨.mov .d (.reg .rcx) (.imm 64),5⟩]
  | .commitments => [loadWord .rsi .rsp 16 5,loadWord .rdx .rsp 48 5,loadWord .rcx .rsp 88 5]
  | .proofs => [loadWord .rsi .rsp 24 5,loadWord .rdx .rsp 40 5,loadWord .rcx .rsp 112 5]
  | .scaled => [loadWord .rsi .rsp 24 5,loadWord .rdx .rsp 64 5,loadWord .rcx .rsp 112 5]) ++
  [loadWord .r8 .rsp 80 5]

def code (b : Linear) := fetch b ++ store ++ arrange

def checked (adx : Bool) (b : Linear) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem linked (adx : Bool) (b : Linear) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (b : Linear) : call b ∈ Calls.calls adx .verify := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Linear) (s : Cpu) :=
  Native.Rights c.auth s (code b)

theorem replay {c : Context} (b : Linear) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (linked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
