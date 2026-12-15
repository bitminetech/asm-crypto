import Proofs.HMACSHA256.X86Scheduling

namespace Crypto.BlsFp2SignBit.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem child_scoped (parent : Authority) (scope : BorrowScope) : ScopedAuthority scope (childAuthority parent scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

end Crypto.BlsFp2SignBit.X86_64
