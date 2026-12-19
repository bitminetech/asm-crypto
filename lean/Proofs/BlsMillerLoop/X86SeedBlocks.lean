import Proofs.BlsMillerLoop.X86SeedRegisters
import Proofs.BlsMillerLoop.SeedAccess

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure SeedBlock (s t : X86.Cpu) (len : Word) (out : Arm64.Memory) : Prop where
  kept : Carried s t
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + len
  live : t.ms = none
  mem : memory t = out

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_prefix)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord copy_one_effect copy_six_prefix zeroWord zero_prefix)

theorem six_pc (s : Cpu) (live : s.ms = none) : (execute ((List.range 6).map copyOneWord).flatten s).rip = s.rip + 46#64 := by
  have code : ((List.range 6).map copyOneWord).flatten =
      copyOneWord 0 ++ copyOneWord 1 ++ copyOneWord 2 ++ copyOneWord 3 ++ copyOneWord 4 ++ copyOneWord 5 := rfl
  simp only [code, execute_append, copy_one_effect, live, BitVec.add_assoc, Nat.reduceMul,
    if_neg (by decide : ¬(1 : Nat) = 0), if_neg (by decide : ¬(2 : Nat) = 0),
    if_neg (by decide : ¬(3 : Nat) = 0), if_neg (by decide : ¬(4 : Nat) = 0), if_neg (by decide : ¬(5 : Nat) = 0)]
  rfl

variable {read write : Word → Prop}

theorem xy_copy (s : Cpu) (live : s.ms = none)
    (a : CopyAccess read write (dst s) (src s) 36) :
    SeedBlock s (execute (List.replicate 24 copyWord).flatten s) 336#64
      (copyWords (memory s) (dst s) (src s) 24) := by
  have h := copy_prefix s live a.dest a.source (.inr a.apart) 24 (by decide)
  exact ⟨(xy_keep s live 24).2.2,h.stack,h.pc,h.live,h.memory⟩

theorem limb_copy (s : Cpu) (live : s.ms = none)
    (a : CopyAccess read write (dst s) (src s) 6) :
    SeedBlock s (execute ((List.range 6).map copyOneWord).flatten s) 46#64
      (copyWords (memory s) (dst s) (src s) 6) := by
  have h := copy_six_prefix s live a.dest a.source a.apart 6 (Nat.le_refl _)
  exact ⟨(copy_keep s live 6).2,(copy_keep s live 6).1,six_pc s live,h.2.2.2,h.1⟩

theorem zero_fill (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rax = 0#64) (n : Nat) :
    SeedBlock s (execute (List.replicate n zeroWord).flatten s) (BitVec.ofNat 64 (7*n))
      (writeWords (memory s) (s.regs.get .rcx) (fun _ => 0#64) n) := by
  have h := zero_prefix s live zero n
  have r := zero_keep s live zero n
  exact ⟨r.2,r.1,h.2.2.2.2,h.2.2.2.1,h.1⟩

#print axioms six_pc
#print axioms xy_copy
#print axioms limb_copy
#print axioms zero_fill

end Crypto.BlsMillerLoop.X86_64
