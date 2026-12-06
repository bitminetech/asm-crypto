import Proofs.Ed25519PublicKey.X86PointMulImages

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (decodeAt fetch fetch_loaded loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

inductive PointControlForm : Instr → Prop where
  | maskShift : PointControlForm mulScalarShift
  | maskNegate : PointControlForm mulNegMask
  | exponentShift : PointControlForm ⟨.shift .shr .q (.reg .rax) .cl, 3⟩

structure PointControlAccess (image : List (Array UInt8)) (base : Val) (authority : Authority)
    (s : Cpu) (i : Instr) : Prop where
  site : ∃ off : Nat, off < 2^64 ∧ s.rip = base + BitVec.ofNat 64 off ∧
    decodeAt pointDecode image off = some i
  code : loaded image base s
  live : s.ms = none
  form : PointControlForm i
  grant : PermittedAccesses authority s i []

inductive PointLocalPath (image : List (Array UInt8)) (base : Val) (authority : Authority) : Cpu → Cpu → Prop where
  | fragment {s t : Cpu} : MachineSeedPath pointDecode image base authority s t → PointLocalPath image base authority s t
  | control {s : Cpu} {i : Instr} :
    s.ms = none → fetch pointDecode image base s = some i → PointControlForm i →
    PermittedAccesses authority s i [] → PointLocalPath image base authority s (step i s)
  | trans {s t u : Cpu} : PointLocalPath image base authority s t →
    PointLocalPath image base authority t u → PointLocalPath image base authority s u

theorem PointLocalPath.fromControl {image base authority s i}
    (place : PointControlAccess image base authority s i) :
    PointLocalPath image base authority s (step i s) := by
  obtain ⟨_, fits, site, instr⟩ := place.site
  exact .control place.live (fetch_loaded place.code site fits instr) place.form place.grant

abbrev PointMulAccess := MachineSeedAccess pointDecode pointMulImage
abbrev PointMulPath := PointLocalPath pointMulImage

def mulMaskLoaded (s : Cpu) := run mulMaskLoad s
def mulMaskShifted (s : Cpu) := step mulScalarShift (mulMaskLoaded s)
def mulMaskBit (s : Cpu) := step mulMaskAnd (mulMaskShifted s)
def mulMaskSigned (s : Cpu) := step mulNegMask (mulMaskBit s)
def mulMasked (s : Cpu) := step mulClearIndex (mulMaskSigned s)

structure MulMaskAccess (base : Val) (authority : Authority) (s : Cpu) : Prop where
  load : PointMulAccess base authority s mulMaskLoad
  shift : PointControlAccess pointMulImage base authority (mulMaskLoaded s) mulScalarShift
  bit : PointMulAccess base authority (mulMaskShifted s) [mulMaskAnd]
  negate : PointControlAccess pointMulImage base authority (mulMaskBit s) mulNegMask
  clear : PointMulAccess base authority (mulMaskSigned s) [mulClearIndex]

theorem mulMask_replays {base authority s} (place : MulMaskAccess base authority s) :
    PointMulPath base authority s (mulMasked s) := by
  exact .trans (.fragment (MachineSeedPath.fragment place.load))
    (.trans (.fromControl place.shift)
      (.trans (.fragment (MachineSeedPath.fragment place.bit))
        (.trans (.fromControl place.negate) (.fragment (MachineSeedPath.fragment place.clear)))))

end Crypto.Ed25519.PublicKey.X86_64
