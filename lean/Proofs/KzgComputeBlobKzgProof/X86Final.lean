import Proofs.KzgComputeBlobKzgProof.X86Answer
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def finalBound := max encodeBound ADX.encodeBound

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k : Nat} {es : Record} {image : HashImage}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    {env : Environment c} {alt : Environment d}

variable {other : TrustedSetup}

theorem Public.encode (same : Public s t size) (one : Conditions image c st) (two : Conditions image d other)
    (p : Checked image c env k es u) (q : Checked image d alt k es v)
    (a : Destination image c st u) (b : Destination image d other v) :
    ∃ events x y, Done image c st env (k + finalBound + 8 + 16) events x ∧
      Done image d other alt (k + finalBound + 8 + 16) events y := by
  have eq : successLeg base s = successLeg base t := rfl
  rcases (show profile = .baseline ∨ profile = .sha by cases profile <;> simp) with variant | variant
  ·
    have west : Encoding c u := ⟨a.call,a.args,a.intact,one.baseline variant,a.valid⟩
    have east : Encoding d v := ⟨b.call,b.args,b.intact,two.baseline variant,b.valid⟩
    obtain ⟨f,x,y,bound,left,right⟩ :=
      encode_pair west east env alt es.length same.areas same.stack_eq (a.link.trans b.link.symm)
    have lim : f.length ≤ finalBound := bound.trans (Nat.le_max_left _ _)
    obtain ⟨_,l,r⟩ := a.finish (p.compress variant left lim) one left.idle left.resume left.pc left.bytes
    obtain ⟨_,h,z⟩ := b.finish (q.compress variant right lim) two right.idle right.resume right.pc right.bytes
    rw [← eq] at h
    exact same.exit l h r z
  ·
    have west : ADX.Encoding c u := ⟨a.call,a.args,a.intact,one.adx variant,a.valid⟩
    have east : ADX.Encoding d v := ⟨b.call,b.args,b.intact,two.adx variant,b.valid⟩
    obtain ⟨f,x,y,bound,left,right⟩ :=
      ADX.encode_pair west east env alt es.length same.areas same.stack_eq (a.link.trans b.link.symm)
    have lim : f.length ≤ finalBound := bound.trans (Nat.le_max_right _ _)
    obtain ⟨_,l,r⟩ := a.finish (p.compressADX variant left lim) one left.idle left.resume left.pc left.bytes
    obtain ⟨_,h,z⟩ := b.finish (q.compressADX variant right lim) two right.idle right.resume right.pc right.bytes
    rw [← eq] at h
    exact same.exit l h r z

#print axioms Public.encode
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
