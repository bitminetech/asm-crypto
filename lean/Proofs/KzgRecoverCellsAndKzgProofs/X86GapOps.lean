import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterPlan
import Proofs.KzgRecoverCellsAndKzgProofs.GapMemory

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan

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
  | init | reset | test | find | back | save | next

def offset : Block → Nat
  | .init => 370
  | .reset => 375
  | .test => 377
  | .find => 383
  | .back => 390
  | .save => 396
  | .next => 408

def code : Block → List Instr
  | .init => [⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩,⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩]
  | .reset => [⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩]
  | .test => [⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 0)),4⟩,⟨.jcc .ae 13,2⟩]
  | .find => [⟨.bin .cmp .q (.mem {base := some .rbp,index := some .rcx,scale := .s8}) (.reg .rdx),5⟩,
    ⟨.jcc .e 18,2⟩]
  | .back => [⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩,⟨.jmp (.rel (-19#64)),2⟩]
  | .save => [⟨.mov .q (.mem {base := some .r13,index := some .r8,scale := .s8,disp := 1581056}) (.reg .rdx),8⟩,
    ⟨.bin .add .q (.reg .r8) (.imm 1),4⟩]
  | .next => [⟨.bin .add .q (.reg .rdx) (.imm 1),4⟩,⟨.bin .cmp .q (.reg .rdx) (.imm 128),7⟩,
    ⟨.jcc .b (-46#64),2⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Scan
