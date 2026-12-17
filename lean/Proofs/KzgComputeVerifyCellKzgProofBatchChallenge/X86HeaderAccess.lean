import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86GuardTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

open Crypto.ARM64.Imported (caller_region_read caller_region_write)


open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

theorem AccessRights.store (h : AccessRights b stk fixed auth) {r : Region}
    (valid : r.Valid) (held : ∀ p, r.Contains p → (ownership b stk fixed).exclusive p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    DataPermitted auth ⟨true,r.base + BitVec.ofNat 64 off,8⟩ := by
  intro p hit
  obtain ⟨j,lt,rfl⟩ := hit
  change j < 8 at lt
  apply h.write
  apply held
  change r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)


theorem AccessRights.header (h : AccessRights b stk fixed auth)
    {l : ListBuffer} {w n : Nat} (v : l.Valid w n) (member : l.region ∈ b.shared)
    (off : Nat) (fits : off + 8 ≤ 24) :
    Read auth (l.region.base + BitVec.ofNat 64 off) :=
  h.word v.extent (fun _ hit => .inl (.inl ⟨_,member,hit⟩)) off
    (by have := v.room; have := v.header; omega)

theorem AccessRights.capacity (h : AccessRights b stk fixed auth) (v : b.Valid q) :
    Read auth b.scratch.base := by
  simpa using h.word v.scratch (fun _ hit => .inr (.inr (.inl hit))) 0 v.header

#print axioms AccessRights.header
#print axioms AccessRights.store
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
