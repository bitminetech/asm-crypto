import Proofs.KzgRecoverCellsAndKzgProofs.X86RootIndexPair
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCopy

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open X86
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (family replay_sequence checkSequence)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.HMACSHA256.X86_64 (rangeEvents)


open Crypto.ChaCha20.X86_64 (execute fromReg)
open Blocks (Context Installed Path)

open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)

inductive Site where
  | one | root | lead | stride

def offset : Site → Nat
  | .one => 443
  | .root => 552
  | .lead => 603
  | .stride => 836

def code : Site → List Instr
  | .one => [loadWord .rax .rcx 0 3,storeQ .rdx .rax 0 3,
    loadWord .rax .rcx 8 4,storeQ .rdx .rax 8 4,
    loadWord .rax .rcx 16 4,storeQ .rdx .rax 16 4,
    loadWord .rax .rcx 24 4,storeQ .rdx .rax 24 4]
  | .root => [loadWord .rax .rsi 0 3,storeQ .r12 .rax 0 4,
    loadWord .rax .rsi 8 4,storeQ .r12 .rax 8 5,
    loadWord .rax .rsi 16 4,storeQ .r12 .rax 16 5,
    loadWord .rax .rsi 24 4,storeQ .r12 .rax 24 5]
  | .lead => [loadWord .rdx .rsi 0 3,storeQ .rsi .rdx 32 4,
    loadWord .rdx .rsi 8 4,storeQ .rsi .rdx 40 4,
    loadWord .rdx .rsi 16 4,storeQ .rsi .rdx 48 4,
    loadWord .rdx .rsi 24 4,storeQ .rsi .rdx 56 4]
  | .stride => [loadWord .rax .rsi 0 3,storeQ .rdi .rax 0 3,
    loadWord .rax .rsi 8 4,storeQ .rdi .rax 8 4,
    loadWord .rax .rsi 16 4,storeQ .rdi .rax 16 4,
    loadWord .rax .rsi 24 4,storeQ .rdi .rax 24 4]

def checked (adx : Bool) (k : Site) :=
  checkSequence (Calls.bytes adx .recover) (offset k) (code k)

theorem linked (adx : Bool) (k : Site) : checked adx k = true := by
  cases k <;> cases adx
  all_goals decide +kernel

theorem log (k : Site) (s : Cpu) : eventsFor (code k) s = rangeEvents (code k) s := by
  cases k
  all_goals rfl

def Grants (c : Context) (b : Site) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code b)

theorem replay {c : Context} (b : Site) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (rangeEvents (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (linked c.adx b) pc c.text image grants
  rw [events,log] at path
  exact path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.WordLoop
