import Proofs.BlsMillerLoop.ARMSeedRegisters
import Proofs.BlsMillerLoop.SeedAccess

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

structure SeedBlock (s t : Arm64.State) (len : Word) (out : Arm64.Memory) : Prop where
  kept : Carried s t
  stack : t.sp = s.sp
  pc : t.pc = s.pc + len
  live : t.status = s.status
  mem : memory t = out

open Crypto.ARM64.Imported (runDecoded)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair copy_prefix zero_prefix)
open Crypto.BlsMiller (Allows word_reads word_writes)

theorem paired_copy (s : Arm64.State) (n : Nat)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (pairTarget s) (pairSource s) (2*n)) :
    SeedBlock s (runDecoded (List.replicate n pairCopy).flatten s) (BitVec.ofNat 64 (8*n))
      (copyWords s.mem (pairTarget s) (pairSource s) (2*n)) := by
  have h := copy_prefix s (2*n) a.dest a.source (.inr a.apart)
    (word_reads a.source a.reads (Nat.le_refl _)) (word_writes a.dest a.writes (Nat.le_refl _))
    n (Nat.le_refl _)
  exact ⟨copy_keep s n,h.stack,h.pc,h.live,h.memory⟩

theorem paired_zero (s : Arm64.State) (n : Nat)
    (v : (copiedRegion (pairTarget s) (2*n)).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (pairTarget s) (2*n))) :
    SeedBlock s (runDecoded (List.replicate n zeroPair) s) (BitVec.ofNat 64 (4*n))
      (writeWords s.mem (pairTarget s) (fun _ => 0#64) (2*n)) := by
  have h := zero_prefix s n (word_writes v wr (Nat.le_refl _))
  exact ⟨zero_keep s n,h.stack,h.pc,h.live,h.memory⟩

#print axioms paired_copy
#print axioms paired_zero

end Crypto.BlsMillerLoop.ARM64
