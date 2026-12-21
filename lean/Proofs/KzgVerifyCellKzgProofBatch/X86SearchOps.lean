import Proofs.KzgVerifyCellKzgProofBatch.X86KeyProbe

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 34000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
open Native (checkSequence eventsFor replay_sequence)

inductive Part where
  | reset | test | fetch | advance | insert | publish

def offset : Part → Nat
  | .reset => 356
  | .test => 368
  | .fetch => 384
  | .advance => 507
  | .insert => 518
  | .publish => 535

def element (r : GPR) : Operand := .mem {base := some .rsi,index := some r,scale := .s8}

def ops : Part → List Instr
  | .reset => [⟨.bin .add .q (.reg .rdi) (.reg .rbp),3⟩,
      ⟨.mov .q (.mem (fromReg .rsp 96)) (.imm 0),9⟩]
  | .test => [loadWord .rax .rsp 96 5,⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 88)),5⟩,
      ⟨.jcc .ae 134,6⟩]
  | .fetch => [loadWord .rsi .rsp 0 4,⟨.mov .q (.reg .rsi) (element .rax),4⟩]
  | .advance => [⟨.bin .add .q (.mem (fromReg .rsp 96)) (.imm 1),6⟩,⟨.jmp (.rel (-150#64)),5⟩]
  | .insert => [loadWord .rsi .rsp 0 4,⟨.mov .q (element .rax) (.reg .rdi),4⟩,
      ⟨.bin .add .q (.reg .rax) (.imm 1),4⟩,⟨.mov .q (.mem (fromReg .rsp 88)) (.reg .rax),5⟩]
  | .publish => [loadWord .rax .rsp 96 5,loadWord .rcx .rsp 104 5,loadWord .rsi .rsp 8 5,
      ⟨.mov .q (element .rcx) (.reg .rax),4⟩]

theorem linked (adx : Bool) (p : Part) :
    checkSequence (Calls.bytes adx .verify) (offset p) (ops p) = true := by
  cases p <;> cases adx <;> decide +kernel

def Grants (c : Context) (p : Part) (s : Cpu) :=
  Native.Rights c.auth s (ops p)

theorem replay {c : Context} (p : Part) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset p))
    (image : Installed c s) (access : Grants c p s) :
    Path c s (eventsFor (ops p) s) (execute (ops p) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset p) (ops := ops p)
    (linked c.adx p) pc c.text image access
  rwa [events] at path

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
