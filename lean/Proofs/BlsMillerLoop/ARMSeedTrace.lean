import Proofs.BlsMillerLoop.ARMSeedBlocks
import Proofs.BlsFp12CyclotomicPow.ARMZeroTrace
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair zero_prefix_trace writeZeroEvents)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries pairCode series_events WordGrants)
open Crypto.BlsMiller (Allows word_reads word_writes)

theorem pair_code (n : Nat) : (List.replicate n pairCopy).flatten = pairCode n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,pairCode]
    rfl

theorem pair_events (s : Arm64.State) (n : Nat)
    (a : CopyAccess (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
      (pairTarget s) (pairSource s) (2*n)) :
    decodedEvents (List.replicate n pairCopy).flatten s =
      pairEventsSeries n s.pc s.sp (pairSource s) (pairTarget s) := by
  have grant : WordGrants s.mem (pairSource s) (pairTarget s) (2*n) :=
    fun i hi => ⟨word_reads a.source a.reads (n := 2*n) (Nat.le_refl _) ⟨i,hi⟩,
      word_writes a.dest a.writes (n := 2*n) (Nat.le_refl _) ⟨i,hi⟩⟩
  rw [pair_code]
  exact series_events n s grant

theorem clear_events (s : Arm64.State) (n : Nat)
    (v : (copiedRegion (pairTarget s) (2*n)).Valid)
    (wr : Allows (fun p => s.mem.canWrite p 1 = true) (copiedRegion (pairTarget s) (2*n))) :
    decodedEvents (List.replicate n zeroPair) s = writeZeroEvents n s.pc s.sp (pairTarget s) :=
  zero_prefix_trace s n (word_writes v wr (Nat.le_refl _))

#print axioms pair_code
#print axioms pair_events
#print axioms clear_events

end Crypto.BlsMillerLoop.ARM64
