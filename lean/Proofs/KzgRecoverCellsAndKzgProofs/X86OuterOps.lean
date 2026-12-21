import Proofs.KzgRecoverCellsAndKzgProofs.X86WordLoop
import Proofs.KzgRecoverCellsAndKzgProofs.ShortCopy

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors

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
  | seed | zero | test | load | select | lead | count | advance

def offset : Block → Nat
  | .seed => 421
  | .zero => 473
  | .test => 482
  | .load => 498
  | .select => 533
  | .lead => 586
  | .count => 634
  | .advance => 770

def code : Block → List Instr
  | .seed => [storeQ .rsp .r8 24 5,⟨.lea .q .rsi (fromReg .r13 1576960),7⟩,
    ⟨.lea .q .rcx {ripRel := true,disp := 4528},7⟩,⟨.lea .q .rdx (fromReg .rsi 0),3⟩]
  | .zero => [⟨.mov .q (.mem (fromReg .rsp 8)) (.imm 0),9⟩]
  | .test => [loadWord .rax .rsp 8 5,⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 24)),5⟩,
    ⟨.jcc .ae 283,6⟩]
  | .load => [⟨.mov .q (.reg .rax) (.mem {base := some .r13,index := some .rax,scale := .s8,disp := 1581056}),8⟩,
    ⟨.bin .xor .d (.reg .rsi) (.reg .rsi),2⟩,⟨.mov .d (.reg .rcx) (.imm 7),5⟩]
  | .select => [⟨.shift .shl .q (.reg .rsi) (.imm8 5),4⟩,
    ⟨.lea .q .rsi {base := some .r13,index := some .rsi,disp := 1572864},8⟩,
    ⟨.lea .q .r12 (fromReg .r13 1582080),7⟩]
  | .lead => [loadWord .rax .rsp 8 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    ⟨.lea .q .rsi {base := some .r13,index := some .rax,disp := 1576960},8⟩]
  | .count => [loadWord .rax .rsp 8 5,storeQ .rsp .rax 16 5]
  | .advance => [⟨.bin .add .q (.mem (fromReg .rsp 8)) (.imm 1),6⟩,⟨.jmp (.rel (-299#64)),5⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
