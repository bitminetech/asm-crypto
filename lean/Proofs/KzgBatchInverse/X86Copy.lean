import Proofs.KzgBatchInverse.X86Test
import Proofs.KzgBatchInverse.Copy

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord load_word_effect save_word_effect)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def oneWord (k : Transfer) (off : Val) (len : Nat) : List Instr :=
  match k with
  | .output => [loadWord .rax .rsp off len, saveWord .r15 off .rax (len-1)]
  | .product => [loadWord .rax .rsp (32#64+off) 5,saveWord .rsp off .rax len]
  | .inverse => [loadWord .rax .rsp off len,saveWord .rsp (32#64+off) .rax 5]

def stepSize (k : Transfer) (len : Nat) : Val := match k with
  | .output => BitVec.ofNat 64 len + BitVec.ofNat 64 (len-1)
  | _ => BitVec.ofNat 64 len + 5#64

def moved (k : Transfer) (s : Cpu) (off : Val) (len : Nat) : Cpu :=
  let x := s.mem.readSize .q (k.source (s.regs.get .rsp) + off)
  {s with regs := s.regs.set .rax x, rip := s.rip + stepSize k len,
          mem := s.mem.writeSize .q (k.dest (s.regs.get .rsp) (s.regs.get .r15) + off) x}

theorem move_effect (k : Transfer) (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    execute (oneWord k off len) s = moved k s off len := by
  cases k <;> simp only [oneWord,execute,List.foldl_cons,List.foldl_nil] <;>
    rw [load_word_effect _ _ _ _ _ live,save_word_effect _ _ _ _ _ (by exact live)] <;>
    simp (config := {decide := true}) [moved,Transfer.source,Transfer.dest,stepSize,BitVec.add_assoc]
  rw [BitVec.add_comm (5#64)]

def copyBlock (k : Transfer) :=
  oneWord k 0#64 4 ++ oneWord k 8#64 5 ++ oneWord k 16#64 5 ++ oneWord k 24#64 5
def saveInverse := span false 91 8
def backJump := span false 99 1

theorem copy_bytes :
    savePrefix = copyBlock .output ∧ saveOutput = copyBlock .output ∧
    saveProduct = copyBlock .product ∧ saveInverse = copyBlock .inverse ∧
    backStep = saveInverse ++ backJump := by decide +kernel

def movedBlock (k : Transfer) (s : Cpu) :=
  (moved k (moved k (moved k (moved k s 0#64 4) 8#64 5) 16#64 5) 24#64 5)

theorem block_effect (k : Transfer) (s : Cpu) (live : s.ms = none) :
    execute (copyBlock k) s = movedBlock k s := by

  simp only [copyBlock,execute_append]
  rw [move_effect _ _ 0#64 _ live,move_effect _ _ 8#64 _ (by exact live),
    move_effect _ _ 16#64 _ (by exact live),move_effect _ _ 24#64 _ (by exact live)]
  rfl

structure Copied (k : Transfer) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (match k with | .output => 34#64 | _ => 39#64)
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  memory : byteView t.mem = copiedMemory 4 (byteView s.mem) (k.source (s.regs.get .rsp))
    (k.dest (s.regs.get .rsp) (s.regs.get .r15))

theorem copy_effects (k : Transfer) (s : Cpu) (live : s.ms = none) :
    Copied k s (execute (copyBlock k) s) := by
  rw [block_effect _ _ live]
  refine ⟨?_,live,?_,?_⟩
  · cases k <;> simp [movedBlock,moved,stepSize,BitVec.add_assoc]
  · intro r h
    simp only [movedBlock,moved,Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  · simp (config := {decide := true}) [movedBlock,moved,copiedMemory,
      byteView_read64,byteView_write64,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
