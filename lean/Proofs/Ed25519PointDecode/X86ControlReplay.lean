import Proofs.Ed25519PointDecode.X86ControlStores
import Proofs.Ed25519PointDecode.X86FieldArguments

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment observedDataGrants fragmentPlacement_fromText)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (returnCode)

set_option maxRecDepth 18000 in
theorem controlFragments :
    checkedFragment decode instructions 96 initializeConstants = true ∧
    checkedFragment decode instructions 614 [selectRoot 32 5] = true ∧
    checkedFragment decode instructions 619 firstCheck = true ∧
    checkedFragment decode instructions 694 secondCheck = true ∧
    checkedFragment decode instructions 798 [selectRoot 160 8] = true ∧
    checkedFragment decode instructions 819 nonzeroCheck = true ∧
    checkedFragment decode instructions 841 negativeZero = true ∧
    checkedFragment decode instructions 850 parityCheck = true ∧
    checkedFragment decode instructions 907 outputCoordinates = true ∧
    checkedFragment decode instructions 1027 success = true ∧
    checkedFragment decode instructions 1031 rejectStatus = true ∧
    checkedFragment decode instructions 1035 (returnCode 360#64 7) = true := by decide +kernel

inductive ControlFragment where
  | init | select | first | second | corrected | nonzero | negzero | parity | output | success | reject | returnToCaller
  deriving DecidableEq

def ControlFragment.offset : ControlFragment → Nat
  | .init => 96
  | .select => 614
  | .first => 619
  | .second => 694
  | .corrected => 798
  | .nonzero => 819
  | .negzero => 841
  | .parity => 850
  | .output => 907
  | .success => 1027
  | .reject => 1031
  | .returnToCaller => 1035

def ControlFragment.code : ControlFragment → List Instr
  | .init => initializeConstants
  | .select => [selectRoot 32 5]
  | .first => firstCheck
  | .second => secondCheck
  | .corrected => [selectRoot 160 8]
  | .nonzero => nonzeroCheck
  | .negzero => negativeZero
  | .parity => parityCheck
  | .output => outputCoordinates
  | .success => X86_64.success
  | .reject => rejectStatus
  | .returnToCaller => returnCode 360#64 7

theorem ControlFragment.checked (f : ControlFragment) :
    checkedFragment decode instructions f.offset f.code = true := by
  rcases controlFragments with ⟨a, b, c, d, e, f', g, h, i, j, k, l⟩
  cases f
  all_goals assumption

theorem ControlFragment.replay (f : ControlFragment) {base : Val} {s : Cpu} {auth : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 f.offset) (text : loaded instructions base s)
    (rights : CodeAuthority instructions base auth)
    (data : observedDataGrants auth f.code s) (live : (run f.code s).ms = none) :
    MachineSeedPath decode instructions base auth s (run f.code s) :=
  MachineSeedPath.fragment (fragmentPlacement_fromText f.checked pc text rights data live)


open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Block.X86_64 (MachineSeedReplay)

def textAddress (base p : Val) : Prop :=
  ∃ j < byteLength instructions, p = base + BitVec.ofNat 64 j

def decoderAuthority (base : Val) (auth : Authority) : Authority :=
  ⟨auth.readable, fun p => auth.writable p ∧ ¬textAddress base p,
    fun p => auth.executable p ∧ textAddress base p⟩

theorem decoderTextAuthority (base : Val) (auth : Authority)
    (text : ∀ i < byteLength instructions,
      canonical (base + BitVec.ofNat 64 i) = true ∧ auth.executable (base + BitVec.ofNat 64 i)) :
    CodeAuthority instructions base (decoderAuthority base auth) := by
  refine ⟨?_, fun _ x w => w.2 x.2⟩
  intro i fit
  exact ⟨(text i fit).1, (text i fit).2, i, fit, rfl⟩

theorem replayInAmbient {base : Val} {auth : Authority} {s out : Cpu} {ops : List Instr}
    {events : List Crypto.X86_64.Event}
    (path : MachineSeedReplay decode instructions base (decoderAuthority base auth) s ops events out) :
    MachineSeedReplay decode instructions base auth s ops events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form observed rights _ tail =>
    refine .step live fetch form observed ⟨fun p hit => ⟨(rights.1 p hit).1, (rights.1 p hit).2.1⟩, ?_⟩ tail
    intro a present p hit
    obtain ⟨address, grant⟩ := rights.2 a present p hit
    refine ⟨address, ?_⟩
    cases h : a.write
    · simpa only [h, Bool.false_eq_true, if_false] using grant
    · have access : auth.writable p ∧ ¬textAddress base p := by
        simpa only [h, if_true] using grant
      simpa only [if_true] using access.1

theorem ControlFragment.ambientReplay (f : ControlFragment) {base : Val} {s : Cpu} {auth : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 f.offset) (bytes : loaded instructions base s)
    (text : ∀ i < byteLength instructions,
      canonical (base + BitVec.ofNat 64 i) = true ∧ auth.executable (base + BitVec.ofNat 64 i))
    (data : observedDataGrants (decoderAuthority base auth) f.code s)
    (live : (run f.code s).ms = none) :
    MachineSeedPath decode instructions base auth s (run f.code s) := by
  obtain ⟨ops, events, path⟩ := f.replay pc bytes (decoderTextAuthority base auth text) data live
  exact ⟨ops, events, replayInAmbient path⟩


end Crypto.Ed25519.PointDecode.X86_64
