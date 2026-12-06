import Proofs.Ed25519PublicKey.X86LinkedPublicKey
import Proofs.Ed25519PublicKey.CallerGeometry

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

def publicKeyScope (windows : Bool) (base : Val) (s : Cpu) : BorrowScope :=
  callScope (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem routineFetch_overlay {windows base routine s m scope}
    (agree : KeepsBorrowed scope s.mem.read m.read)
    (owned : ∀ j < (routineExtent (x86Profile windows) routine).2,
      scope.protected (imageBase windows base routine + BitVec.ofNat 64 j)) :
    routineFetch windows base routine {s with mem := m} = routineFetch windows base routine s := by
  cases routine <;> simp only [routineFetch]
  all_goals first
    | apply Crypto.X86_64.FieldReplay.fetch_agrees agree
    | apply Crypto.Ed25519.Freeze.X86_64.fetch_agrees agree
    | apply Crypto.Poly1305.X86_64.fetch_agrees agree
    | apply Crypto.X25519.Add.X86_64.fetch_agrees agree
  all_goals
    intro j bound
    apply owned j
    cases windows <;> exact bound

theorem publicKeyScope_code {windows base s}
    (entry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (routine : LinkedRoutine) (j : Nat) (bound : j < (routineExtent (x86Profile windows) routine).2) :
    (publicKeyScope windows base s).protected (imageBase windows base routine + BitVec.ofNat 64 j) := by
  apply Or.inl
  apply Or.inl
  exact ⟨routine, caller_region_contains_offset _ (entry.textExtent routine) j bound⟩

end Crypto.Ed25519.PublicKey.X86_64
