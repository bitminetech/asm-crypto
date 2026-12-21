import Proofs.KzgRecoverCellsAndKzgProofs.X86DuplicatePlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed Path)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

open Transforms (Step)

def call (_adx : Bool) : Step → CellRoutine.Call
  | .forward => ⟨921,"crypto_kzg_fft",-15616⟩
  | .numerator => ⟨1064,"crypto_kzg_fft",-15616⟩
  | .shift => ⟨1093,"crypto_kzg_coset_fft",-14960⟩
  | .denominator => ⟨1143,"crypto_kzg_coset_fft",-14960⟩
  | .restore => ⟨1305,"crypto_kzg_coset_fft",-14960⟩

def offset : Step → Nat
  | .forward => 893
  | .numerator => 1033
  | .shift => 1069
  | .denominator => 1119
  | .restore => 1281

def code (adx : Bool) : Step → List Instr
  | .forward => [⟨.lea .q .rdi (fromReg .r13 1048576),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 11941 else 12053},7⟩,
    ⟨.lea .q .rdx (fromReg .r13 524288),7⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := -16601#64},7⟩]
  | .numerator => [⟨.lea .q .rdi (fromReg .r13 262144),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 11801 else 11913},7⟩,
    ⟨.lea .q .rdx (fromReg .r13 524288),7⟩,⟨.mov .q (.reg .rbp) (.reg .rdx),3⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := -16736#64},7⟩]
  | .shift => [⟨.lea .q .rdi (fromReg .r13 262144),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 11765 else 11877},7⟩,
    ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := -16773#64},7⟩]
  | .denominator => [⟨.lea .q .rdi (fromReg .r13 1048576),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 11715 else 11827},7⟩,
    ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := -16823#64},7⟩]
  | .restore => [⟨.lea .q .rdi (fromReg .r13 262144),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 11553 else 11665},7⟩,
    ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := -16977#64},7⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Spectral
