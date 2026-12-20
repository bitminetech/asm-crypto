import Proofs.KzgVerifyBlobKzgProofBatch.X86EntrancePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Calculate (move shift)

def addReg (d r : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg r),3⟩
def pointer (dst src : GPR) := [loadWord dst src 8 4,addReg dst src]
def payload := pointer .rbp .rsi ++ pointer .r12 .rdx ++ pointer .rax .rcx ++
  [storeQ .rsp .rax 72 5,⟨.bin .add .q (.reg .r14) (.imm 8),4⟩]
def times (n : Val) : Instr := ⟨.imulr .q .rcx (.reg .r13) (some n),7⟩
def strides := [leaWord .rax .r14 532480 7,times 144,move .rdx .r13,shift .rdx 5]
def store (d : Val) := storeQ .rsp .rax d (if d = 0 then 4 else 5)
def advance := addReg .rax
def slots := [store 0,advance .rcx,store 8,advance .rcx,store 16,advance .rdx,store 24,
  advance .rdx,store 32,advance .rdx,store 40,advance .rdx,store 48,advance .rcx,store 56]
def finish := [times 160,⟨.lea .q .rax {base := some .rax,index := some .rcx,disp := 88},5⟩,store 64,
  ⟨.mov .q (.mem (fromReg .rsp 80)) (.imm 0),9⟩]

def start := 69
def ops := payload ++ strides ++ slots ++ finish

def checked (adx : Bool) (p : Placement) :=
  Block.checkSequence (Calls.bytes adx p) start ops

theorem linked (adx : Bool) {p : Placement} (profile : p ∈ (Calls.profiles adx)) :
    checked adx p = true := by
  have all : (Calls.profiles adx).all (checked adx) = true := by
    cases adx <;> decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
