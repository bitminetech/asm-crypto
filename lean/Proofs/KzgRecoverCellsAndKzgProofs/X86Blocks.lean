import Proofs.KzgRecoverCellsAndKzgProofs.X86Reject
import Proofs.KzgBatchImages.X86IndexFlow
import Proofs.KzgBatchImages.X86Short
import Proofs.KzgVerifyCellKzgProofBatch.X86Placed

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (startCode reportShort guardOps leave)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open X86
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (family replay_sequence checkSequence)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Poly1305.X86_64 (move loadWord saveWord)
open Crypto.ChaCha20.X86_64 (fromReg)

def pointer (r : GPR) (n : Nat) : List Instr :=
  [loadWord .rax r 8 n,⟨.bin .add .q (.reg r) (.reg .rax),3⟩]

inductive Part where
  | save | capacity | advance | length | low | high | pointers | checkResult | zero | restore | short | shortLeave | mismatch | mismatchLeave | few | fewLeave | many

def offset : Part → Nat
  | .save => 0
  | .capacity => 32
  | .advance => 59
  | .length => 71
  | .low => 82
  | .high => 92
  | .pointers => 104
  | .checkResult => 131
  | .zero => 1334
  | .restore => 1339
  | .short => 1354
  | .shortLeave => 1359
  | .mismatch => 1374
  | .mismatchLeave => 1379
  | .few => 1394
  | .fewLeave => 1399
  | .many => 1414

def code : Part → List Instr
  | .save => startCode .recover
  | .capacity => guardOps false
  | .advance => [⟨.bin .add .q (.reg .r13) (.imm 8),4⟩,loadWord .rax .rbp 16 4,saveWord .rsp 0 .rax 4]
  | .length => BatchImages.X86_64.Lengths.ops .receivedCells
  | .low => Range.low
  | .high => Range.high
  | .pointers => pointer .rbp 4 ++ pointer .r12 5 ++ [move .rdi .rbp,⟨.lea .q .rsi (fromReg .rsp 0),4⟩]
  | .checkResult => [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne 1199,6⟩]
  | .zero => [⟨.mov .d (.reg .rax) (.imm 0),5⟩]
  | .restore => leave .recover
  | .short => [reportShort]
  | .shortLeave => leave .recover
  | .mismatch => Gate.errorOps .mismatch
  | .mismatchLeave => leave .recover
  | .few => Gate.errorOps .few
  | .fewLeave => leave .recover
  | .many => Gate.errorOps .many

theorem checkResult (v : Input) :
    code .checkResult = BatchImages.IndexCheck.X86_64.test (.recover v) := rfl

def checked (adx : Bool) (k : Part) :=
  checkSequence (Calls.bytes adx .recover) (offset k) (code k)

theorem bound (adx : Bool) (k : Part) : checked adx k = true := by
  cases k <;> cases adx
  all_goals decide +kernel

theorem log (k : Part) (s : Cpu) : eventsFor (code k) s = rangeEvents (code k) s := by
  cases k
  all_goals rfl

theorem replay {base : Address} {auth : Authority} (adx : Bool) (k : Part) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (offset k))
    (text : CodeAuthority (Calls.bytes adx .recover) base auth)
    (image : loaded (Calls.bytes adx .recover) base s)
    (rights : Crypto.Kzg.CellChallenge.X86_64.Ready auth s (code k)) :
    LinkedReplay (family (Calls.bytes adx .recover) base) auth s
      (rangeEvents (code k) s) (X86.run (code k) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset k) (ops := code k)
    (bound adx k) pc text image rights
  rwa [events,log] at path

#print axioms bound
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
