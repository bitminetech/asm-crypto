import Proofs.BlsPsi2.X86ADXSelectLoop
import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsG1Add.X86SelectLoop

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords)

def selectionMany (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => iteration (selectionMany s n)

def chosenWord (s : Cpu) (finite : Bool) (i : Nat) :=
  (byteView s.mem).read64
    ((if finite then s.regs.get .rsi else s.regs.get .rdi)+BitVec.ofNat 64 (8*i))

structure SelectionRegions (s : Cpu) : Prop where
  dst : (copiedRegion (s.regs.get .rdi) 12).Valid
  src : (copiedRegion (s.regs.get .rsi) 12).Valid
  separate : (copiedRegion (s.regs.get .rdi) 12).Disjoint (copiedRegion (s.regs.get .rsi) 12)

structure Selected (s t : Cpu) (finite : Bool) (n : Nat) : Prop where
  pc : t.rip = if n = 12 then s.rip+30#64 else s.rip
  count : t.regs.get .rcx = BitVec.ofNat 64 (12-n)
  mask : t.regs.get .r12 = s.regs.get .r12
  point : t.regs.get .rbx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  dst : t.regs.get .rdi = s.regs.get .rdi+BitVec.ofNat 64 (8*n)
  src : t.regs.get .rsi = s.regs.get .rsi+BitVec.ofNat 64 (8*n)
  live : t.ms = none
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rdi) (chosenWord s finite) n

attribute [local irreducible] selectionMany in
theorem many_selected (s : Cpu) (rights : SelectionRegions s) (finite : Bool)
    (mask : s.regs.get .r12 = finiteMask finite) (count : s.regs.get .rcx = 12#64)
    (live : s.ms = none) (valid : canonical s.rip = true) (n : Nat) (fits : n ≤ 12) :
    Selected s (selectionMany s n) finite n := by
  induction n with
  | zero =>
    rw [selectionMany]
    exact ⟨rfl,count,rfl,rfl,rfl,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm,live,rfl⟩
  | succ n ih =>
    let t := selectionMany s n
    have p : Selected s t finite n := ih (by omega)
    have down : t.regs.get .rcx = BitVec.ofNat 64 (12-(n+1)+1) := by
      rw [p.count,show 12 - n = 12 - (n+1) + 1 by omega]
    have correct : canonical t.rip = true := by rw [p.pc,if_neg (by omega)]; exact valid
    have one := iteration_effect t finite ⟨12-(n+1),by omega⟩ (p.mask.trans mask) p.live down correct
    rw [selectionMany]
    refine ⟨?_,one.count,one.mask.trans p.mask,one.point.trans p.point,
      one.stack.trans p.stack,?_,?_,one.live,?_⟩
    · rw [one.pc,p.pc,if_neg (by omega : n ≠ 12)]
      by_cases done : n+1 = 12
      · rw [if_pos done,if_pos (by omega : 12-(n+1) = 0)]
      · rw [if_neg done,if_neg (by omega : 12-(n+1) ≠ 0)]
    · rw [one.dst,p.dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [one.src,p.src,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · let pointer := if finite then s.regs.get .rsi else s.regs.get .rdi
      have chosen : (if finite then t.regs.get .rsi else t.regs.get .rdi) =
          pointer+BitVec.ofNat 64 (8*n) := by
        cases finite
        · exact p.dst
        · exact p.src
      have legal : (copiedRegion pointer 12).Valid := by
        cases finite
        · exact rights.dst
        · exact rights.src
      have apart : s.regs.get .rdi = pointer ∨
          (copiedRegion (s.regs.get .rdi) 12).Disjoint (copiedRegion pointer 12) := by
        cases finite
        · exact .inl rfl
        · exact .inr rights.separate
      rw [one.memory,byteView_write64,byteView_read64,chosen,p.dst,p.memory,
        later_read _ _ _ _ _ _ _ rights.dst legal apart (by omega) (by omega)]
      rfl

end Crypto.BlsPsi2.X86_64.ADX
