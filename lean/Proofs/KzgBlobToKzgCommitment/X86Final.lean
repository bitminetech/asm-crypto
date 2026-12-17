import Proofs.KzgBlobToKzgCommitment.X86Stages
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k limit : Nat}
    {c : Invocation rom profile base s size} {env : Environment c} {es f : Trace}


open EthLib.Cryptography.Kzg (TrustedSetup Blob)
open Crypto.BlsG1Double (readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable {st : TrustedSetup}

def successLeg (base : Val) (s : Cpu) : Trace :=
  successTrace base

theorem Destination.finish (a : Destination c st u)
    (p : Checked c env k es v) (intact : Intact c v)
    (resume : Resume s u v)
    (pc : v.rip = u.mem.readSize .q (u.regs.get .rsp))
    (bytes : (readWords (Crypto.X86_64.byteView v.mem) (buffers s size).output.base).bytes =
      Crypto.BlsG1Compress.reference (readPoint (Crypto.X86_64.byteView u.mem) (buffers s size).point.base)) :
    ∃ w, Checked c env (k + 8) (es ++ successLeg base s) w ∧ Restoring c st w 168 := by
  have after := a.anchor.after resume
  obtain ⟨w,turn⟩ :=
    mark_success env es.length intact after (pc.trans a.link)
  have next := p.step turn.run (by change 1 ≤ 8;decide)
  refine ⟨w,next,turn.intact,turn.resume,turn.pc,.inl rfl,?_,?_⟩
  · rw [a.value,answer,turn.result,if_pos rfl,turn.kept.commitment_eq,commitment,bytes]
  · intro ne
    exact (ne turn.result).elim

def finalBound := max encodeBound ADX.encodeBound

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k : Nat} {es : Trace}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    {env : Environment c} {alt : Environment d}

variable {other : TrustedSetup}

theorem Public.encode (same : Public s t size) (one : Conditions c st) (two : Conditions d other)
    (p : Checked c env k es u) (q : Checked d alt k es v)
    (a : Destination c st u) (b : Destination d other v) :
    ∃ events x y, Done c st env (k + finalBound + 8 + 16) events x ∧
      Done d other alt (k + finalBound + 8 + 16) events y := by
  have eq : successLeg base s = successLeg base t := by rfl
  rcases (show profile = .baseline ∨ profile = .sha by cases profile <;> simp) with variant | variant
  ·
    have west : Encoding c u := ⟨a.call,a.args,a.intact,one.baseline variant,a.valid⟩
    have east : Encoding d v := ⟨b.call,b.args,b.intact,two.baseline variant,b.valid⟩
    obtain ⟨f,x,y,bound,left,right⟩ :=
      encode_pair west east env alt es.length same.areas same.stack_eq (a.link.trans b.link.symm)
    have lim : f.length ≤ finalBound := bound.trans (Nat.le_max_left _ _)
    obtain ⟨_,l,r⟩ := a.finish (p.compress variant left lim) left.intact left.resume left.pc left.bytes
    obtain ⟨_,h,z⟩ := b.finish (q.compress variant right lim) right.intact right.resume right.pc right.bytes
    rw [← eq] at h
    exact same.exit l h r z
  ·
    have west : ADX.Encoding c u := ⟨a.call,a.args,a.intact,one.adx variant,a.valid⟩
    have east : ADX.Encoding d v := ⟨b.call,b.args,b.intact,two.adx variant,b.valid⟩
    obtain ⟨f,x,y,bound,left,right⟩ :=
      ADX.encode_pair west east env alt es.length same.areas same.stack_eq (a.link.trans b.link.symm)
    have lim : f.length ≤ finalBound := bound.trans (Nat.le_max_right _ _)
    obtain ⟨_,l,r⟩ := a.finish (p.compressADX variant left lim) left.intact left.resume left.pc left.bytes
    obtain ⟨_,h,z⟩ := b.finish (q.compressADX variant right lim) right.intact right.resume right.pc right.bytes
    rw [← eq] at h
    exact same.exit l h r z

#print axioms Public.encode
end Crypto.Kzg.BlobToKzgCommitment.X86_64
