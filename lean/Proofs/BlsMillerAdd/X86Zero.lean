import Proofs.BlsMillerAdd.X86Copy
import Proofs.BlsG2Add.X86CopyFill

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG2Add.X86_64 (leaQ zeroReg zeroStore zeroFold zero_fold)

structure FillBlock (s t : Cpu) (off : Val) (words : Nat → Val) (n size : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .r14+off) words n
  held (r : GPR) : r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip+BitVec.ofNat 64 size
  live : t.ms = none


def zeroWords (offset : Val) (width count : Nat) : List Instr :=
  [leaQ .rcx (fromReg .r14 offset) width,zeroReg .rax] ++ (List.replicate count zeroStore).flatten

def zeroPrepared (s : Cpu) (off : Val) (width : Nat) : Cpu :=
  execute [leaQ .rcx (fromReg .r14 off) width,zeroReg .rax] s

theorem zero_prepared (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    zeroPrepared s off width =
      {s with
        regs := (s.regs.set .rcx (s.regs.get .r14+off)).set .rax 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor+1},rip := s.rip+BitVec.ofNat 64 (width+2)} := by
  change step (zeroReg .rax) (step (leaQ .rcx (fromReg .r14 off) width) s) = _
  rw [show step (leaQ .rcx (fromReg .r14 off) width) s = _ from lea_reg _ _ _ _ _ live]
  rw [zeroReg,step_xor_reg_reg .d .rax .rax (by exact live)]
  simp [Value.writeView,Value.trunc,BitVec.ofNat_add,BitVec.add_assoc]

theorem zero_code (s : Cpu) (off : Val) (width n : Nat) :
    execute (zeroWords off width n) s = zeroFold n (zeroPrepared s off width) := by
  unfold zeroWords zeroPrepared
  rw [execute_append]
  generalize execute [leaQ .rcx (fromReg .r14 off) width, zeroReg .rax] s = init
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) zeroStore = List.replicate n zeroStore ++ [zeroStore] from
      List.replicate_succ',List.flatten_append,execute_append,ih]
    rfl

theorem fill_zero [Crypto.BlsG2Double.X86_64.FeatureProfile] (s : Cpu) (off : Val) (width n : Nat) (live : s.ms = none) :
    FillBlock s (execute (zeroWords off width n) s) off (fun _ => 0) n (width+2+7*n) := by
  let t := zeroPrepared s off width
  have init := zero_prepared s off width live
  have ready : t.ms = none := by change (zeroPrepared s off width).ms = _; rw [init]; exact live
  have memory : t.mem = s.mem := by change (zeroPrepared s off width).mem = _; rw [init]
  have ptr : t.regs.get .rcx = s.regs.get .r14+off := by
    change (zeroPrepared s off width).regs.get .rcx = _
    rw [init,Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rcx by decide),Regs.get_set_same]
  have clear : t.regs.get .rax = 0#64 := by
    change (zeroPrepared s off width).regs.get .rax = _
    rw [init,Regs.get_set_same]
    rfl
  have after : t.rip = s.rip+BitVec.ofNat 64 (width+2) := by change (zeroPrepared s off width).rip = _; rw [init]
  rw [zero_code]
  have facts := zero_fold t ready n
  refine ⟨?_,?_,?_,facts.live⟩
  · rw [facts.memory,memory,ptr,clear]
    rfl
  · intro r other _ notA
    rw [facts.kept r other,show t = _ from init,Regs.get_set_ne _ _ _ _ (Ne.symm notA),
      Regs.get_set_ne _ _ _ _ (Ne.symm other)]
  · rw [facts.pc,after,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]

#print axioms zero_prepared
#print axioms zero_code
#print axioms fill_zero

end Crypto.BlsMillerAdd.X86_64
