import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)

def code : Site → List Instr
  | .extended => [leaWord .rdi .r13 262144 7,⟨.mov .d (.reg .rcx) (.imm 262144),5⟩,
    ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
  | .coefficients => [leaWord .rdi .r13 786432 7,⟨.mov .d (.reg .rcx) (.imm 262144),5⟩,
    ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]

def setupCheck (adx : Bool) (b : Site) :=
  checkSequence (Calls.bytes adx .recover) b.start (code b)

theorem setupLinked (adx : Bool) (b : Site) : setupCheck adx b = true := by
  cases b <;> cases adx <;> decide +kernel

def SetupGrants (c : Context) (b : Site) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code b)

theorem setupReplay {c : Context} (b : Site) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 b.start)
    (image : Installed c s) (grants : SetupGrants c b s) :
    Blocks.Path c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := b.start) (ops := code b)
    (setupLinked c.adx b) pc c.text image grants
  rwa [events] at path

#print axioms setupLinked
#print axioms setupReplay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
