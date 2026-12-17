import Proofs.KzgProofImpl.X86Invert
import Proofs.KzgProofImpl.X86Probe

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord WriteWord)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Kzg.BatchInverse (Stored)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) : ReadWord c.auth (b.base + BitVec.ofNat 64 (8*j)) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.read _ (z.readable _ (caller_region_contains_offset _ z.valid _ (by rw [z.width];omega)))

theorem denBlock {r : Request} {f : Stack} (h : Layout r f) {i : Nat} (hi : i < 4096) :
    Block r f (slot r.denom i) := (h.blocks hi .den).z.toBlock

end Crypto.Kzg.ProofImpl.X86_64
