import Proofs.KzgVerifyBlobKzgProofBatch.X86PointCall
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset (eval : Bool) : Nat := if eval then 340 else 287
def call (eval : Bool) : Call :=
  if eval then (382,"crypto_kzg_evaluate",-4272) else (335,"crypto_kzg_challenge",-6848)
def capacity (eval : Bool) : BitVec 64 := if eval then 393216 else 131240

def move (d r : GPR) : Instr := ⟨.mov .q (.reg d) (.reg r),3⟩
def shift (r : GPR) (n : BitVec 8) : Instr := ⟨.shift .shl .q (.reg r) (.imm8 n),4⟩
def plus (r : GPR) (n : Val) : Instr := ⟨.bin .add .q (.reg r) (.mem (fromReg .rsp n)),5⟩
def ops (eval : Bool) : List Instr :=
  [loadWord .rax .rsp 80 5] ++
  (if eval then [shift .rax 5,move .rcx .rax,plus .rcx 24,move .rsi .r14,move .rdi .rax,plus .rdi 16]
   else [move .rcx .rax,shift .rcx 5,plus .rcx 16,move .rdi .rax,shift .rdi 17,
     ⟨.bin .add .q (.reg .rdi) (.reg .rbp),3⟩,⟨.imulr .q .rsi (.reg .rax) (some 48),4⟩,
     ⟨.bin .add .q (.reg .rsi) (.reg .r12),3⟩]) ++
  [leaWord .rdx .r14 131072 7,⟨.mov .q (.mem {base := some .rdx}) (.imm (capacity eval)),7⟩]

theorem linked (eval adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset eval) (ops eval) = true ∧ call eval ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset eval) (ops eval)) = true := by
    cases adx <;> cases eval <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases eval <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
