import Proofs.KzgRecoverCellsAndKzgProofs.X86StridePlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate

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

inductive Block where
  | forward | shifted

def site : Block → Move.Site
  | .forward => .forward
  | .shifted => .shifted

def offset : Block → Nat
  | .forward => 872
  | .shifted => 1098

def code : Block → List Instr
  | _ => [⟨.lea .q .rdi (fromReg .r13 1048576),7⟩,⟨.lea .q .rsi (fromReg .r13 786432),7⟩,
    ⟨.mov .d (.reg .rcx) (.imm 262144),5⟩]

def after (b : Block) := (site b).after

def checked (adx : Bool) (k : Block) :=
  checkSequence (Calls.bytes adx .recover) (offset k) (code k)

theorem linked (adx : Bool) (k : Block) : checked adx k = true := by
  cases k <;> cases adx
  all_goals decide +kernel

theorem log (k : Block) (s : Cpu) : eventsFor (code k) s = rangeEvents (code k) s := by
  cases k
  all_goals rfl

def Grants (c : Context) (b : Block) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code b)

theorem replay {c : Context} (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (rangeEvents (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (linked c.adx b) pc c.text image grants
  rw [events,log] at path
  exact path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
