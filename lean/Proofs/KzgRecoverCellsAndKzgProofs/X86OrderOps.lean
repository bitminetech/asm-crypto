import Proofs.KzgRecoverCellsAndKzgProofs.X86Screen
import Proofs.KzgRecoverCellsAndKzgProofs.Outcome

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending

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

inductive Block where
  | init | test | compare | back | reject

def offset : Block → Nat
  | .init => 140
  | .test => 145
  | .compare => 151
  | .back => 167
  | .reject => 1421

def code : Block → List Instr
  | .init => [⟨.mov .d (.reg .rcx) (.imm 1),5⟩]
  | .test => [⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 0)),4⟩,⟨.jcc .ae 22,2⟩]
  | .compare => [⟨.mov .q (.reg .rax) (.mem {base := some .rbp,index := some .rcx,scale := .s8}),5⟩,
    ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp,index := some .rcx,scale := .s8,disp := -8}),5⟩,
    ⟨.jcc .be 1254,6⟩]
  | .back => [⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩,⟨.jmp (.rel (-28#64)),2⟩]
  | .reject => [⟨.mov .d (.reg .rax) (.imm 18),5⟩,⟨.jmp (.rel (-89#64)),2⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
