import Proofs.KzgComputeKzgProof.ARMFinal
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {fpcr : BitVec 32} {fp : BitVec 32}

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st other : TrustedSetup}

def budget (decoder core compression writer : Nat) :=
  32 + 8 + parserBound + 8 + 8 + decoder + 8 + 8 + core + 8 + compression + 8 + writer + 8 + 16

noncomputable def stepBound (c : Invocation rom base s size) :=
  budget decodeLimit (openingLimit c) finalBound encodeLimit

private theorem shortBound (a b x y : Nat) : 32 + 8 + 16 ≤ budget a b x y := by unfold budget;omega
private theorem rejectBound (a b x y : Nat) :
    32 + 8 + parserBound + 8 + 16 ≤ budget a b x y := by unfold budget;omega
private theorem pointBound (a b x y : Nat) :
    32 + 8 + parserBound + 8 + 8 + a + 8 + 16 ≤ budget a b x y := by unfold budget;omega

theorem Public.pointCode_eq (same : Public s t size) : pointCode s = pointCode t := by
  rw [pointCode,pointCode,same.point]

theorem Public.legs (same : Public s t size) (base : Word) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ decodeLeg base s = decodeLeg base t ∧
    pointLeg base s = pointLeg base t ∧ openingLeg base s = openingLeg base t ∧
    compressLeg base s = compressLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,decodeLeg,pointLeg,openingLeg,compressLeg,same.pointCode_eq,same.areas,same.stack_eq,same.code,and_self]

private abbrev prefixLength (_ : Checked c env fpcr k es u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.ARM64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.ARM64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs d).symm)⟩

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size) (fpcr : BitVec 32) (fp : BitVec 32)
    (one : Conditions c st) (two : Conditions d other) (same : Public s t size) :
    ∃ events x y, Done c st env fpcr (stepBound c) events x ∧ Done d other alt fp (stepBound c) events y := by
  obtain ⟨tiny,parse,status,decoding,point,compute,compress⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny (st := st) fpcr short
    obtain ⟨_,q,right⟩ := second.tiny (st := other) fp short
    rw [← initial,← tiny] at q
    obtain ⟨e,x,y,l,r⟩ := same.exit p q left right
    exact ⟨e,x,y,l.weaken (shortBound _ _ _ _),r.weaken (shortBound _ _ _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,p,a⟩ := first.parse fpcr fit
  obtain ⟨_,q,b⟩ := second.parse fp fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (narrowed (same.parse a b))
  obtain ⟨_,v,i⟩ := a.next p pa0
  obtain ⟨_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases ok : codeFor s = 0
  · obtain ⟨_,r,e⟩ := i.proceed v one ok
    obtain ⟨_,s₁,f⟩ := j.proceed w two (same.code.symm.trans ok)
    rw [← decoding] at s₁
    obtain ⟨_,_,_,bound,la,lb⟩ :=
      decode_pair e.entry f.entry env alt (prefixLength r)
        same.point same.areas same.stack_eq (e.link.trans f.link.symm)
    obtain ⟨_,p₁,x⟩ := e.next r la bound
    obtain ⟨_,q₁,y⟩ := f.next s₁ lb bound
    rw [← point] at q₁
    by_cases good : pointCode s = 0
    · obtain ⟨_,p₂,h⟩ := x.proceed p₁ one good
      obtain ⟨_,q₂,k⟩ := y.proceed q₁ two (same.pointCode_eq.symm.trans good)
      rw [← compute] at q₂
      obtain ⟨_,_,_,lim,west,east⟩ :=
        opening_pair h.entry k.entry env alt (prefixLength p₂) same (h.link.trans k.link.symm)
      obtain ⟨_,p₃,aa⟩ := h.next p₂ one west lim
      obtain ⟨_,q₃,bb⟩ := k.next q₂ two east lim
      rw [← compress] at q₃
      exact same.encode one two p₃ q₃ aa bb
    · have bad : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact good
      obtain ⟨es,l,r,pl,qr⟩ := same.exit p₁ q₁ (x.failed (st := st) good) (y.failed (st := other) bad)
      exact ⟨es,l,r,pl.weaken (pointBound _ _ _ _),qr.weaken (pointBound _ _ _ _)⟩
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    obtain ⟨e,x,y,l,r⟩ := same.exit v w (i.failed (st := st) ok) (j.failed (st := other) bad)
    exact ⟨e,x,y,l.weaken (rejectBound _ _ _ _),r.weaken (rejectBound _ _ _ _)⟩

#print axioms paired
end Crypto.Kzg.ComputeKzgProof.ARM64
