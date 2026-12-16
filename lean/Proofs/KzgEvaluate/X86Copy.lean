import Proofs.KzgEvaluate.X86Registers

namespace Crypto.Kzg.Evaluate.X86_64

open Crypto.Kzg.BatchInverse (Stored residue stored_transfer)
open Crypto.BlsG1Neg (copiedMemory)
set_option maxRecDepth 21000
set_option maxHeartbeats 5000000


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord load_word_effect save_word_effect)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

def pair (off : Val) (len : Nat) := [loadWord .rax .rsp off (if off = 0 then 4 else 5),saveWord .rbx off .rax len]

def moved (s : Cpu) (off : Val) (len : Nat) : Cpu :=
  let x := s.mem.readSize .q (s.regs.get .rsp + (off))
  {s with regs := s.regs.set .rax x, rip := s.rip + (if off = 0 then 4#64 else 5#64) + BitVec.ofNat 64 len,
          mem := s.mem.writeSize .q (s.regs.get .rbx + off) x}

theorem pair_effect (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    execute (pair off len) s = moved s off len := by
  simp only [pair,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,save_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [moved] <;> split <;> rfl

attribute [local irreducible] moved

theorem moved_live (s : Cpu) (off : Val) (len : Nat) : (moved s off len).ms = s.ms := by
  rw [moved]

theorem copy_pairs :
    copy = pair 0 3 ++ pair 8 4 ++ pair 16 4 ++ pair 24 4 := by decide +kernel

structure Copied (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 34#64
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  memory : byteView t.mem = copiedMemory 4 (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbx)

theorem copy_effect (s : Cpu) (live : s.ms = none) : Copied s (execute copy s) := by
  rw [copy_pairs,execute_append,execute_append,execute_append]
  rw [pair_effect _ 0 _ live,pair_effect _ 8 _ (by simp only [moved_live,live]),
    pair_effect _ 16 _ (by simp only [moved_live,live]),pair_effect _ 24 _ (by simp only [moved_live,live])]
  refine ⟨?_,by simp only [moved_live,live],?_,?_⟩
  · simp [moved,BitVec.add_assoc]
  · intro r h
    simp only [moved,Regs.get_set_ne _ _ _ _ (Ne.symm h)]
  · simp (config := {decide := true}) [moved,copiedMemory,byteView_read64,byteView_write64,BitVec.add_assoc]

theorem Copied.stored {origin s t : Cpu} (c : Copied s t)
    (r : Registers origin s) (l : Layout (request origin) (layoutAt origin)) :
    Stored (request origin).dest (byteView s.mem) (byteView t.mem)
      (residue (byteView s.mem) (temp (layoutAt origin)).base) := by
  rw [c.memory,r.stack,r.dest]
  exact stored_transfer (byteView s.mem) (temp (layoutAt origin)) (request origin).dest l.temporary.valid l.result.valid rfl rfl
    (l.locals (a := (request origin).dest) (fun _ hp => .inr (.inr hp))).1

end Crypto.Kzg.Evaluate.X86_64
