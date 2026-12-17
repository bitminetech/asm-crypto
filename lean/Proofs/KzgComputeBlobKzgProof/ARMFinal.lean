import Proofs.KzgComputeBlobKzgProof.ARMAnswer
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k limit : Nat}
    {c : Invocation rom base s size} {env : Environment rom base s size} {fpcr : BitVec 32} {es : Record} {f : Trace} {image : HashImage}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def finalBound := encodeBound

variable {base : Word} {s t u v : State} {size k : Nat} {es : Record} {image : HashImage}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {fpcr : BitVec 32} {fp : BitVec 32}

variable {other : TrustedSetup}

theorem Public.encode (same : Public s t size) (one : Conditions image c st) (two : Conditions image d other)
    (p : Checked image c env fpcr k es u) (q : Checked image d alt fp k es v)
    (a : Destination image c st u) (b : Destination image d other v) :
    ∃ events x y, Done image c st env fpcr (k + finalBound + 8 + 16) events x ∧
      Done image d other alt fp (k + finalBound + 8 + 16) events y := by
  have eq : successLeg base s = successLeg base t := by rw [successLeg,successLeg,same.stack_eq]
  have west : Encoding c u := ⟨a.call,a.args,a.intact,one.compress,a.valid⟩
  have east : Encoding d v := ⟨b.call,b.args,b.intact,two.compress,b.valid⟩
  obtain ⟨f,x,y,bound,left,right⟩ :=
    encode_pair west east env alt es.length same.areas same.stack_eq (a.link.trans b.link.symm)
  have lim : f.length ≤ finalBound := bound.trans (Nat.le_refl _)
  obtain ⟨_,l,r⟩ := a.finish (p.compress left lim) one left.idle left.resume left.pc left.bytes
  obtain ⟨_,h,z⟩ := b.finish (q.compress right lim) two right.idle right.resume right.pc right.bytes
  rw [← eq] at h
  exact same.exit l h r z

#print axioms Public.encode
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
