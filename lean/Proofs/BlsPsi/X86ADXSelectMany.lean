import Proofs.BlsPsi.X86ADXSelectLoop
import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsG1Add.X86SelectLoop

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords)

def selectionMany (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => iteration (selectionMany s n)

def chosenWord (s : Cpu) (finite : Bool) (i : Nat) :=
  (byteView s.mem).read64
    ((if finite then s.regs.get .rdi else s.regs.get .rsi)+BitVec.ofNat 64 (8*i))

structure SelectionRegions (s : Cpu) : Prop where
  dst : (copiedRegion (s.regs.get .r8) 36).Valid
  old : (copiedRegion (s.regs.get .rsi) 36).Valid
  src : (copiedRegion (s.regs.get .rdi) 36).Valid
  separateOld : (copiedRegion (s.regs.get .r8) 36).Disjoint (copiedRegion (s.regs.get .rsi) 36)
  separateSrc : (copiedRegion (s.regs.get .r8) 36).Disjoint (copiedRegion (s.regs.get .rdi) 36)

structure Selected (s t : Cpu) (finite : Bool) (n : Nat) : Prop where
  pc : t.rip = if n = 36 then s.rip+34#64 else s.rip
  count : t.regs.get .rcx = BitVec.ofNat 64 (36-n)
  mask : t.regs.get .r13 = s.regs.get .r13
  point : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  dst : t.regs.get .r8 = s.regs.get .r8+BitVec.ofNat 64 (8*n)
  old : t.regs.get .rsi = s.regs.get .rsi+BitVec.ofNat 64 (8*n)
  src : t.regs.get .rdi = s.regs.get .rdi+BitVec.ofNat 64 (8*n)
  live : t.ms = none
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .r8) (chosenWord s finite) n

attribute [local irreducible] selectionMany in
theorem many_selected (s : Cpu) (rights : SelectionRegions s) (finite : Bool)
    (mask : s.regs.get .r13 = finiteMask finite) (count : s.regs.get .rcx = 36#64)
    (live : s.ms = none) (valid : canonical s.rip = true) (n : Nat) (fits : n ≤ 36) :
    Selected s (selectionMany s n) finite n := by
  induction n with
  | zero =>
    rw [selectionMany]
    exact ⟨rfl,count,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,live,rfl⟩
  | succ n ih =>
    let t := selectionMany s n
    have p : Selected s t finite n := ih (by omega)
    have down : t.regs.get .rcx = BitVec.ofNat 64 (36-(n+1)+1) := by
      rw [p.count,show 36 - n = 36 - (n+1) + 1 by omega]
    have correct : canonical t.rip = true := by rw [p.pc,if_neg (by omega)]; exact valid
    have one := iteration_effect t finite ⟨36-(n+1),by omega⟩ (p.mask.trans mask) p.live down correct
    rw [selectionMany]
    refine ⟨?_,one.count,one.mask.trans p.mask,one.point.trans p.point,
      one.stack.trans p.stack,?_,?_,?_,one.live,?_⟩
    · rw [one.pc,p.pc,if_neg (by omega : n ≠ 36)]
      by_cases done : n+1 = 36
      · rw [if_pos done,if_pos (by omega : 36-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 36-(n+1) ≠ 0)]
    · rw [one.dst,p.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.old,p.old,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.src,p.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · let pointer := if finite then s.regs.get .rdi else s.regs.get .rsi
      have chosen : (if finite then t.regs.get .rdi else t.regs.get .rsi) =
          pointer+BitVec.ofNat 64 (8*n) := by
        cases finite
        · exact p.old
        · exact p.src
      have legal : (copiedRegion pointer 36).Valid := by
        cases finite
        · exact rights.old
        · exact rights.src
      have apart : s.regs.get .r8 = pointer ∨
          (copiedRegion (s.regs.get .r8) 36).Disjoint (copiedRegion pointer 36) := by
        cases finite
        · exact .inr rights.separateOld
        · exact .inr rights.separateSrc
      rw [one.memory,byteView_write64,byteView_read64,chosen,p.dst,p.memory,
        later_read _ _ _ _ _ _ _ rights.dst legal apart (by omega) (by omega)]
      rfl

end Crypto.BlsPsi.X86_64.ADX
