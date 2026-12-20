import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeCall
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader
import Proofs.KzgCellChallenge.X86Domain

set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 36000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ loadQ)
open Crypto.Poly1305.X86_64 (leaWord)

def first : List Instr := [
  loadQ .rdi .rsp 56 5,⟨.imulr .q .rax (.reg .r13) (some 160),7⟩,
  leaWord .rcx .rax 32 4,leaWord .rax .rax 56 4,storeQ .rdi .rax 0 3,
  ⟨.mov .q (.mem (fromReg .rdi 8)) (.imm 24),8⟩,storeQ .rdi .rcx 16 4]

def domain : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := 0x2cb8}),7⟩,storeQ .rdi .rax 24 4,
  ⟨.mov .q (.reg .rax) (.mem {ripRel := true,disp := 0x2cb5}),7⟩,storeQ .rdi .rax 32 4,
  ⟨.mov .q (.reg .rax) (.imm Transcript.elements),10⟩,storeQ .rdi .rax 40 4,
  ⟨.mov .q (.reg .rax) (.reg .r13),3⟩,⟨.bswap .q .rax,3⟩,storeQ .rdi .rax 48 4]

def reset : List Instr := [
  leaWord .rax .rdi 56 4,storeQ .rsp .rax 88 5,⟨.mov .q (.mem (fromReg .rsp 80)) (.imm 0),9⟩]
def ops := first ++ domain ++ reset

theorem linked (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) 438 ops = true := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) 438 ops) = true := by
    cases adx <;> decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Header
