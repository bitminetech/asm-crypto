import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductCopyLoop

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop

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

open Pointwise (Stage)
open Crypto.Poly1305.X86_64 (loadWord)

inductive Block where
  | init | prepare | next

def offset (p : Stage) : Block → Nat
  | .init => match p with | .times => 926 | .quotient => 1174
  | .prepare => match p with | .times => 972 | .quotient => 1220
  | .next => match p with | .times => 1016 | .quotient => 1264

def code (_p : Stage) : Block → List Instr
  | .init => [⟨.mov .q (.mem (fromReg .rsp 8)) (.imm 0),9⟩]
  | .prepare => [loadWord .rax .rsp 8 5,⟨.shift .shl .q (.reg .rax) (.imm8 5),4⟩,
    ⟨.lea .q .rdi {base := some .r13,index := some .rax,disp := 262144},8⟩]
  | .next => [⟨.bin .add .q (.mem (fromReg .rsp 8)) (.imm 1),6⟩,
    ⟨.bin .cmp .q (.mem (fromReg .rsp 8)) (.imm 8192),9⟩,⟨.jcc .b (-98#64),2⟩]

def checked (adx : Bool) (p : Stage) (k : Block) :=
  checkSequence (Calls.bytes adx .recover) (offset p k) (code p k)

theorem linked (adx : Bool) (p : Stage) (k : Block) : checked adx p k = true := by
  cases p <;> cases k <;> cases adx
  all_goals decide +kernel

theorem log (p : Stage) (k : Block) (s : Cpu) : eventsFor (code p k) s = rangeEvents (code p k) s := by
  cases p <;> cases k
  all_goals rfl

def Grants (c : Context) (p : Stage) (b : Block) (s : Cpu) :=
  Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s (code p b)

theorem replay {c : Context} (p : Stage) (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset p b))
    (image : Installed c s) (grants : Grants c p b s) :
    Path c s (rangeEvents (code p b) s) (execute (code p b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset p b) (ops := code p b)
    (linked c.adx p b) pc c.text image grants
  rw [events,log] at path
  exact path

#print axioms linked
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
