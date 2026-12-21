import Proofs.KzgRecoverCellsAndKzgProofs.X86TransformRoots

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform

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
  | roots | reverse | reduced

def call (adx : Bool) : Step → CellRoutine.Call
  | .roots => ⟨251,"crypto_kzg_roots_of_unity",-15904⟩
  | .reverse => ⟨343,"crypto_kzg_bit_reversal",if adx then 12672 else 12784⟩
  | .reduced => ⟨365,"crypto_kzg_roots_of_unity",-15904⟩

def offset : Step → Nat
  | .roots => 234
  | .reverse => 322
  | .reduced => 348

def code (adx : Bool) : Step → List Instr
  | .roots => [⟨.lea .q .rdi (fromReg .r13 524288),7⟩,⟨.mov .q (.reg .rsi) (.reg .rdi),3⟩,
    ⟨.lea .q .rdi {ripRel := true,disp := 1213},7⟩]
  | .reverse => [⟨.lea .q .rdi (fromReg .r13 262144),7⟩,
    ⟨.lea .q .rsi {ripRel := true,disp := if adx then 12512 else 12624},7⟩,
    ⟨.lea .q .rdx {ripRel := true,disp := if adx then 12513 else 12625},7⟩]
  | .reduced => [⟨.lea .q .rdi (fromReg .r13 1572864),7⟩,⟨.mov .q (.reg .rsi) (.reg .rdi),3⟩,
    ⟨.lea .q .rdi {ripRel := true,disp := 1083},7⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Transform
