import Proofs.BlsG1Mul.X86ADXChildScopes

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace clippedAuthority clipped_scoped clipped_code_authority)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def doubleCode (base : Val) (p : Val) := ∃ r, (Crypto.BlsG1Double.Standard.X86_64.ADX.imageRegion (doubleBase base) r).Contains p
def addCode (base : Val) (p : Val) := ∃ r, (Crypto.BlsG1Add.Standard.X86_64.ADX.imageRegion (addBase base) r).Contains p

theorem double_scoped_authority (base : Val) (s : Cpu) (outer : Authority) :
    ScopedAuthority (Crypto.BlsG1Double.Standard.X86_64.ADX.scopeAt (doubleBase base) (doubleEntry base s))
      (clippedAuthority outer (Crypto.BlsG1Double.Standard.X86_64.ADX.scopeAt (doubleBase base) (doubleEntry base s)) (doubleCode base)) := by
  apply clipped_scoped
  intro p code
  exact Or.inl (Or.inl code)

theorem double_code_authority (base : Val) (s : Cpu) (outer : Authority)
    (live : s.ms = none) (workspace : (childWorkspace (s.regs.get .rsp)).Valid)
    (extent : ∀ r, (Crypto.BlsG1Double.Standard.X86_64.ADX.imageRegion (doubleBase base) r).Valid)
    (executable : ∀ (r : Crypto.BlsG1Double.Standard.X86_64.ADX.Image) j, j < byteLength r.bytes →
      canonical (r.address (doubleBase base) + BitVec.ofNat 64 j) = true ∧
      outer.executable (r.address (doubleBase base) + BitVec.ofNat 64 j))
    (apart : ∀ r p, (Crypto.BlsG1Double.Standard.X86_64.ADX.imageRegion (doubleBase base) r).Contains p →
      ¬(childWorkspace (s.regs.get .rsp)).Contains p) (r : Crypto.BlsG1Double.Standard.X86_64.ADX.Image) :
    CodeAuthority r.bytes (r.address (doubleBase base))
      (clippedAuthority outer (Crypto.BlsG1Double.Standard.X86_64.ADX.scopeAt (doubleBase base) (doubleEntry base s)) (doubleCode base)) := by
  apply clipped_code_authority outer _ _ _ _ (executable r)
  · intro j fit
    exact ⟨r,caller_region_contains_offset _ (extent r) j fit⟩
  · intro p code exclusive
    obtain ⟨i,hit⟩ := code
    exact apart i p hit (double_exclusive_inside base s live workspace p exclusive)

theorem add_scoped_authority (base : Val) (s : Cpu) (outer : Authority) :
    ScopedAuthority (Crypto.BlsG1Add.Standard.X86_64.ADX.scopeAt (addBase base) (addEntry base s))
      (clippedAuthority outer (Crypto.BlsG1Add.Standard.X86_64.ADX.scopeAt (addBase base) (addEntry base s)) (addCode base)) := by
  apply clipped_scoped
  intro p code
  exact Or.inl (Or.inl code)

theorem add_code_authority (base : Val) (s : Cpu) (outer : Authority)
    (live : s.ms = none) (workspace : (childWorkspace (s.regs.get .rsp)).Valid)
    (extent : ∀ r, (Crypto.BlsG1Add.Standard.X86_64.ADX.imageRegion (addBase base) r).Valid)
    (executable : ∀ (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Image) j, j < byteLength r.bytes →
      canonical (r.address (addBase base) + BitVec.ofNat 64 j) = true ∧
      outer.executable (r.address (addBase base) + BitVec.ofNat 64 j))
    (apart : ∀ r p, (Crypto.BlsG1Add.Standard.X86_64.ADX.imageRegion (addBase base) r).Contains p →
      ¬(childWorkspace (s.regs.get .rsp)).Contains p) (r : Crypto.BlsG1Add.Standard.X86_64.ADX.Image) :
    CodeAuthority r.bytes (r.address (addBase base))
      (clippedAuthority outer (Crypto.BlsG1Add.Standard.X86_64.ADX.scopeAt (addBase base) (addEntry base s)) (addCode base)) := by
  apply clipped_code_authority outer _ _ _ _ (executable r)
  · intro j fit
    exact ⟨r,caller_region_contains_offset _ (extent r) j fit⟩
  · intro p code exclusive
    obtain ⟨i,hit⟩ := code
    exact apart i p hit (add_exclusive_inside base s live workspace p exclusive)

#print axioms double_scoped_authority
#print axioms double_code_authority
#print axioms add_scoped_authority
#print axioms add_code_authority
end Crypto.BlsG1Mul.Standard.X86_64.ADX
