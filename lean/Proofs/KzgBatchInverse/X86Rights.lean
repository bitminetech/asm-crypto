import Proofs.KzgBatchInverse.X86Latch
import Proofs.KzgBatchInverse.Transport

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)




open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
variable {c : Context} {s : Cpu} {b : Region}

open Crypto.Poly1305.X86_64 (localAccesses data_grants_append execute_append loadWord saveWord load_word_effect)
open Crypto.ARM64.Imported (DataAccess)
def ReadWord (a : Authority) (p : Val) :=
  ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧ a.readable (p+BitVec.ofNat 64 j)
def WriteWord (a : Authority) (p : Val) :=
  ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧ a.writable (p+BitVec.ofNat 64 j)

theorem word_grant (a : Authority) (write : Bool) (p : Val)
    (rights : ∀ j < 8, canonical (p+BitVec.ofNat 64 j) = true ∧
      (if write then a.writable (p+BitVec.ofNat 64 j) else a.readable (p+BitVec.ofNat 64 j))) :
    ∀ x ∈ ([⟨write,p,8⟩] : List DataAccess), ∀ y, DataByte x y →
      canonical y = true ∧ (if x.write then a.writable y else a.readable y) := by
  intro _ found _ hit
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨j, width, rfl⟩ := hit
  exact rights _ width

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq parent_trace_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) : ReadWord c.auth (b.base + BitVec.ofNat 64 (8*j)) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.read _ (z.readable _ (caller_region_contains_offset _ z.valid _ (by rw [z.width];omega)))

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.dest.Contains p)
    (j : Nat) (hj : j < 4) : WriteWord c.auth (b.base + BitVec.ofNat 64 (8*j)) := by
  intro k hk
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.write _ (sub _ (caller_region_contains_offset _ z.valid _ (by rw [z.width];omega)))

end Crypto.Kzg.BatchInverse.X86_64
