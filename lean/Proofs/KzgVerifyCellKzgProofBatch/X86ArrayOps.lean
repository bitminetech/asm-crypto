import Proofs.KzgVerifyCellKzgProofBatch.X86Screen
import Proofs.KzgCellChallenge.X86Prefix

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open Blocks (Context Path Installed Passed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ eventsFor)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (checkSequence replay_sequence)

def strides := [leaWord .rax .r15 278528 7,loadWord .rcx .rsp 112 5]

def store (d : Val) := storeQ .rsp .rax d (if d = 0 then 4 else 5)
def scaled : Instr := ⟨.lea .q .rax {base := some .rax,index := some .rcx,scale := .s8},4⟩
def times (n : Val) : Instr := ⟨.imulr .q .rdx (.reg .rcx) (some n),7⟩
def advance : Instr := ⟨.bin .add .q (.reg .rax) (.reg .rdx),3⟩
def copy : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
def shift (n : BitVec 8) : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 n),4⟩
def clear (n : Val) : Instr := ⟨.mov .q (.mem (fromReg .rsp n)) (.imm 0),9⟩

def points := [store 0,scaled,store 8,scaled,store 16,times 144,advance,store 24,advance,store 32]
def scalars := [copy,shift 11,advance,store 40,copy,shift 5,
  advance,store 48,advance,store 56,advance,store 64,advance,store 72]
def finish := [times 2160,⟨.lea .q .rax {base := some .rax,index := some .rdx,disp := 112},5⟩,
  store 80,clear 104,clear 88]

def ops := strides ++ points ++ scalars ++ finish
def checked (adx : Bool) := checkSequence (Calls.bytes adx .verify) 153 ops

theorem linked (adx : Bool) : checked adx = true := by
  cases adx <;> decide +kernel

theorem replay {c : Context} {l : Layout} {v : Input} {s t : Cpu}
    (p : Passed c l v s t) (grants : Crypto.Kzg.CellChallenge.X86_64.Ready c.auth t ops) :
    Path c t (rangeEvents ops t) (execute ops t) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := 153) (ops := ops)
    (linked c.adx) p.pc c.text p.image grants
  have eq : eventsFor ops t = rangeEvents ops t := rfl
  rwa [events,eq] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
