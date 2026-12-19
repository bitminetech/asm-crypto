import Proofs.BlsMillerLoop.RISCVSeedRegisters
import Proofs.BlsMillerLoop.SeedAccess

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure SeedBlock (s t : Crypto.RISCV64.CPU) (len : Word) (out : Arm64.Memory) : Prop where
  kept : Carried s t
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + len
  mem : memory t = out

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop copy_prefix zero_prefix)

variable {read write : Word → Prop}

theorem seed_copy (s : CPU) (n : Nat) (size : n ≤ 72) (pos : 0 < n)
    (cnt : s.reg 7 = BitVec.ofNat 64 n) (a : CopyAccess read write (s.reg 30) (s.reg 29) n) :
    SeedBlock s (loop copyCycle n s) 18#64 (copyWords s.mem (s.reg 30) (s.reg 29) n) := by
  obtain ⟨h,pc⟩ := copy_prefix s n size a.dest a.source a.apart cnt n (Nat.le_refl _)
  rw [if_pos ⟨rfl,pos⟩] at pc
  exact ⟨(copy_keep s n).2,(copy_keep s n).1,pc,h.memory⟩

theorem seed_clear (s : CPU) (n : Nat) (size : n ≤ 72) (pos : 0 < n)
    (cnt : s.reg 7 = BitVec.ofNat 64 n) :
    SeedBlock s (loop zeroCycle n s) 12#64 (writeWords s.mem (s.reg 30) (fun _ => 0#64) n) := by
  obtain ⟨h,pc⟩ := zero_prefix s n size cnt n (Nat.le_refl _)
  rw [if_pos ⟨rfl,pos⟩] at pc
  exact ⟨(zero_keep s n).2,(zero_keep s n).1,pc,h.memory⟩

#print axioms seed_copy
#print axioms seed_clear

end Crypto.BlsMillerLoop.RISCV64
