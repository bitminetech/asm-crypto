import Proofs.BlsMillerLoop.ARMSites
import Proofs.BlsFp12CyclotomicPow.ARMCopy
import Proofs.BlsFp12CyclotomicPow.ARMZero

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (preservesRegisters decoded_register_frame)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)

def seedKeep (i : Nat) : Bool := decide (18 ≤ i)

theorem seed_keep (s : Arm64.State) (ops : List Arm64.Instr)
    (safe : ops.all (preservesRegisters seedKeep) = true) : Carried s (runDecoded ops s) := by
  have h := decoded_register_frame seedKeep ops s safe
  exact ⟨h.regs 19 rfl,h.regs 22 rfl,h.regs 25 rfl,
    h.regs 20 rfl,h.regs 21 rfl,h.regs 23 rfl,
    h.regs 24 rfl,h.regs 26 rfl,h.regs 18 rfl,
    h.regs 27 rfl,h.regs 28 rfl,h.regs 29 rfl,
    h.vectors,h.fpsr,h.threadPointer⟩

theorem copy_keep (s : Arm64.State) (n : Nat) :
    Carried s (runDecoded (List.replicate n pairCopy).flatten s) := by
  apply seed_keep
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.all_append,ih]
    rfl

theorem zero_keep (s : Arm64.State) (n : Nat) :
    Carried s (runDecoded (List.replicate n zeroPair) s) := by
  apply seed_keep
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.all_cons,ih]
    rfl

#print axioms seed_keep
#print axioms copy_keep
#print axioms zero_keep

end Crypto.BlsMillerLoop.ARM64
