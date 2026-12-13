import Proofs.BlsPsi.X86ADXNormalize
import Proofs.BlsG1Double.SelectMemory


namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (advanceReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)

def normMany (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => execute (normalizeWord n) (normMany s n)

def zeroMany (s : Cpu) : Nat → Cpu
  | 0 => s
  | n+1 => execute zeroWord (zeroMany s n)

def normalBytes (n : Nat) : Nat := if n = 0 then 0 else 8*n-2

structure Normalized (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rdx)
    (fun i => (byteView s.mem).read64 (s.regs.get .rcx+BitVec.ofNat 64 (8 * i))) n
  stable : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip+BitVec.ofNat 64 (normalBytes n)

structure Cleared (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (s.regs.get .rcx) (fun _ => 0#64) n
  stable : ∀ r, r ≠ .rcx → t.regs.get r = s.regs.get r
  live : t.ms = none
  zero : t.regs.get .rax = 0#64
  next : t.regs.get .rcx = s.regs.get .rcx+BitVec.ofNat 64 (8*n)
  pc : t.rip = s.rip+BitVec.ofNat 64 (7*n)

attribute [local irreducible] normMany in
theorem normalized_many (s : Cpu) (live : s.ms = none)
    (dst : (copiedRegion (s.regs.get .rdx) 6).Valid)
    (src : (copiedRegion (s.regs.get .rcx) 6).Valid)
    (sep : (copiedRegion (s.regs.get .rdx) 6).Disjoint (copiedRegion (s.regs.get .rcx) 6))
    (n : Nat) (fits : n ≤ 6) : Normalized s (normMany s n) n := by
  induction n with
  | zero => rw [normMany]; exact ⟨rfl,fun _ _ => rfl,live,(BitVec.add_zero _).symm⟩
  | succ n ih =>
    let mid := normMany s n
    have p : Normalized s mid n := ih (by omega)
    have next := normal_word mid n p.live
    rw [normMany]
    refine ⟨?_,fun r h => (next.stable r h).trans (p.stable r h),next.live,?_⟩
    · rw [next.mem,byteView_write64,byteView_read64,p.stable .rdx (by decide),p.stable .rcx (by decide),
        p.memory,later_read _ _ _ _ _ _ _ dst src (.inr sep) (by omega) (by omega)]
      rfl
    · rw [next.pc,p.pc,BitVec.add_assoc,← BitVec.ofNat_add]
      congr 2
      by_cases zero : n = 0
      · simp [normalBytes,zero]
      · simp [normalBytes,zero]
        omega

attribute [local irreducible] zeroMany in
theorem cleared_many (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) (n : Nat) :
    Cleared s (zeroMany s n) n := by
  induction n with
  | zero => rw [zeroMany]; exact ⟨rfl,fun _ _ => rfl,live,zero,(BitVec.add_zero _).symm,(BitVec.add_zero _).symm⟩
  | succ n ih =>
    let mid := zeroMany s n
    have p : Cleared s mid n := ih
    have next := written_zero mid p.zero p.live
    rw [zeroMany]
    refine ⟨?_,fun r h => (next.stable r h).trans (p.stable r h),next.live,next.clear,?_,?_⟩
    · rw [next.mem,byteView_write64,p.next,p.memory]
      rfl
    · rw [next.next,p.next,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [next.pc,p.pc,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]

end Crypto.BlsPsi.X86_64.ADX
