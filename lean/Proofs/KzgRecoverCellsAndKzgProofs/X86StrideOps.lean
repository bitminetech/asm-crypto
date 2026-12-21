import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideWipe

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride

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
  | init | test | args | back

def offset : Block → Nat
  | .init => 797
  | .test => 799
  | .args => 806
  | .back => 866

def code : Block → List Instr
  | .init => [⟨.bin .xor .d (.reg .rcx) (.reg .rcx),2⟩]
  | .test => [⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 8)),5⟩,⟨.jcc .a 66,2⟩]
  | .args => [⟨.mov .q (.reg .rsi) (.reg .rcx),3⟩,⟨.shift .shl .q (.reg .rsi) (.imm8 5),4⟩,
    ⟨.lea .q .rsi {base := some .r13,index := some .rsi,disp := 1576960},8⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rcx),3⟩,⟨.shift .shl .q (.reg .rdi) (.imm8 11),4⟩,
    ⟨.lea .q .rdi {base := some .r13,index := some .rdi,disp := 786432},8⟩]
  | .back => [⟨.bin .add .q (.reg .rcx) (.imm 1),4⟩,⟨.jmp (.rel (-73#64)),2⟩]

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
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
