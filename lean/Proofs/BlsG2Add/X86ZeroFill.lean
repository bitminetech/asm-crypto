import Proofs.BlsG2Add.X86Identity

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)

def zeroStore : List Instr := [storeQ (fromReg .rcx) .rax 3,leaQ .rcx (fromReg .rcx 8) 4]

def zeroPrepared (s : Cpu) (off : Val) (width : Nat) : Cpu :=
  execute [leaQ .rcx (fromReg .r13 off) width,zeroReg .rax] s

theorem zero_prepared (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    zeroPrepared s off width =
      {s with
        regs := (s.regs.set .rcx (s.regs.get .r13+off)).set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor+1},rip := s.rip+BitVec.ofNat 64 (width+2)} := by
  change step (zeroReg .rax) (step (leaQ .rcx (fromReg .r13 off) width) s) = _
  rw [show step (leaQ .rcx (fromReg .r13 off) width) s = _ from lea_reg _ _ _ _ _ live]
  rw [zeroReg,step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView,Value.trunc,BitVec.ofNat_add,BitVec.add_assoc]

def zeroFold : Nat → Cpu → Cpu
  | 0,s => s
  | n+1,s => execute zeroStore (zeroFold n s)

private theorem single_zero (s : Cpu) (live : s.ms = none) :
    execute zeroStore s = {s with
        regs := s.regs.set .rcx (s.regs.get .rcx+8#64),
        mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax),rip := s.rip+7#64} := by
  let stored := step (storeQ (fromReg .rcx) .rax 3) s
  have wrote : stored = _ := save_word_effect s .rcx 0 .rax 3 live
  change step (leaQ .rcx (fromReg .rcx 8) 4) stored = _
  rw [show step (leaQ .rcx (fromReg .rcx 8) 4) stored = _ from lea_reg _ _ _ _ _ (by rw [wrote]; exact live),
    wrote,BitVec.add_assoc]
  simp only [show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
  rfl

structure Cleared (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rcx) (fun _ => s.regs.get .rax) n
  cursor : t.regs.get .rcx = s.regs.get .rcx+BitVec.ofNat 64 (8*n)
  kept (r : GPR) : r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip+BitVec.ofNat 64 (7*n)

theorem zero_fold (s : Cpu) (live : s.ms = none) (n : Nat) : Cleared s (zeroFold n s) n := by
  induction n with
  | zero => exact ⟨rfl,by simp [zeroFold],fun _ _ => rfl,live,by simp [zeroFold]⟩
  | succ n ih =>
    let prev := zeroFold n s
    change Cleared s (execute zeroStore prev) (n+1)
    rw [single_zero _ ih.live]
    refine ⟨?_,?_,?_,ih.live,?_⟩
    · change byteView (prev.mem.writeSize .q (prev.regs.get .rcx) (prev.regs.get .rax)) = _
      rw [byteView_write64,ih.memory,ih.cursor,ih.kept .rax (by decide)]
      rfl
    · simp [Regs.get_set_same,ih.cursor,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · intro r other
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
      exact ih.kept r other
    · change prev.rip+7#64 = _
      rw [ih.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

theorem zero_code (s : Cpu) (off : Val) (width n : Nat) :
    execute (zeroWords off width n) s = zeroFold n (zeroPrepared s off width) := by
  unfold zeroWords zeroPrepared
  rw [execute_append]
  change execute (List.replicate n zeroStore).flatten _ = _
  generalize execute [leaQ .rcx (fromReg .r13 off) width, zeroReg .rax] s = init
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) zeroStore = List.replicate n zeroStore ++ [zeroStore] from
      List.replicate_succ',List.flatten_append,execute_append,ih]
    rfl

end Crypto.BlsG2Add.X86_64
