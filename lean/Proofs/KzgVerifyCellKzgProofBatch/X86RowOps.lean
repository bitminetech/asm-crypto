import Proofs.KzgVerifyCellKzgProofBatch.X86RowControl
import Proofs.KzgVerifyCellKzgProofBatch.X86Sequence

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord)
open Native (checkSequence replay_sequence eventsFor)

abbrev Path (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (Native.family (Calls.bytes c.adx .verify) c.base) c.auth

def args : Rows → List Instr
  | .commitments =>
    [⟨.imulr .q .rdi (.reg .rax) (some 48),4⟩,⟨.bin .add .q (.reg .rdi) (.reg .rbp),3⟩,
     ⟨.imulr .q .rsi (.mem (fromReg .rsp 88)) (some 144),9⟩,
     ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 16)),5⟩]
  | .cells =>
    [⟨.shift .shl .q (.reg .rax) (.imm8 11),4⟩,loadWord .rdx .rsp 32 5,
     ⟨.bin .add .q (.reg .rdx) (.reg .rax),3⟩,
     ⟨.lea .q .rdi {base := some .r13,index := some .rax},5⟩,
     ⟨.lea .q .rsi {ripRel := true,disp := 3278},7⟩]
  | .proofs =>
    [⟨.imulr .q .rdi (.reg .rax) (some 48),4⟩,⟨.bin .add .q (.reg .rdi) (.reg .r14),3⟩,
     ⟨.imulr .q .rsi (.reg .rax) (some 144),7⟩,
     ⟨.bin .add .q (.reg .rsi) (.mem (fromReg .rsp 24)),5⟩]

def reset := [Arrays.clear 104]
def resultTest (r : Rows) : List Instr :=
  [if r = .cells then ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩
    else ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,
   ⟨.jcc .ne (match r with | .commitments => 2009 | .cells => 1704 | .proofs => 1681),6⟩]

def call : Rows → CellRoutine.Call
  | .commitments => ⟨336,"crypto_kzg_validate_g1",-11504⟩
  | .cells => ⟨610,"crypto_kzg_blob_to_poly",-12336⟩
  | .proofs => ⟨671,"crypto_kzg_validate_g1",-11504⟩

def bodyStart : Rows → Nat
  | .commitments => 315
  | .cells => 586
  | .proofs => 652

inductive Block where
  | test | back | args | resultTest

def offset (r : Rows) : Block → Nat
  | .test => (site r).start
  | .back => (site r).increment
  | .args => bodyStart r
  | .resultTest => (call r).1 + 5

def code (r : Rows) : Block → List Instr
  | .test => test r
  | .back => back r
  | .args => args r
  | .resultTest => resultTest r

def checked (adx : Bool) (r : Rows) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset r b) (code r b)

theorem linked (adx : Bool) (r : Rows) (b : Block) : checked adx r b = true := by
  cases r <;> cases b <;> cases adx <;> decide +kernel

theorem member (adx : Bool) (r : Rows) : call r ∈ Calls.calls adx .verify := by
  cases r <;> cases adx <;> decide +kernel

def Grants (c : Context) (r : Rows) (b : Block) (s : Cpu) :=
  Native.Rights c.auth s (code r b)

theorem replay {c : Context} (r : Rows) (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset r b))
    (image : Installed c s) (grants : Grants c r b s) :
    Path c s (eventsFor (code r b) s) (execute (code r b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset r b) (ops := code r b)
    (linked c.adx r b) pc c.text image grants
  rwa [events] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Rows
