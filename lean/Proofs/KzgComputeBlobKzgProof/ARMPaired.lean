import Proofs.KzgComputeBlobKzgProof.ARMFinal
import Proofs.KzgComputeBlobKzgProof.Ownership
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

variable {base : Word} {s t u v : State} {size k : Nat} {es : Record} {image : HashImage}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {fpcr : BitVec 32} {fp : BitVec 32}

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st other : TrustedSetup}

def budget (check hash core compression : Nat) :=
  32 + 8 + check + 8 + 8 + parserBound + 8 + 16 + hash + 8 + core + 8 + compression + 8 + 16

noncomputable def stepBound (image : HashImage) (c : Invocation rom base s size) :=
  budget validateBound (hashBound image base s size) (openingLimit c) finalBound

private theorem shortBound (a b x y : Nat) : 32 + 8 + 16 ≤ budget a b x y := by unfold budget;omega
private theorem rejectBound (a b x y : Nat) :
    32 + 8 + a + 8 + 8 + parserBound + 8 + 16 ≤ budget a b x y := by unfold budget;omega
private theorem invalidBound (a b x y : Nat) :
    32 + 8 + a + 8 + 8 + 16 ≤ budget a b x y := by unfold budget;omega

theorem Public.legs (same : Public s t size) (base : Word) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ validateLeg base s = validateLeg base t ∧
    pointLeg base s = pointLeg base t ∧ hashLeg base s size = hashLeg base t size ∧
    openingLeg base s = openingLeg base t ∧ compressLeg base s = compressLeg base t ∧
    rejectLeg base s = rejectLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,validateLeg,pointLeg,hashLeg,openingLeg,compressLeg,rejectLeg,
    same.areas,same.stack_eq,same.code,same.pointCode_eq,and_self]

private abbrev prefixLength (_ : Checked image c env fpcr k es u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.ARM64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.ARM64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs d).symm)⟩

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size) (fpcr : BitVec 32) (fp : BitVec 32)
    (one : Conditions image c st) (two : Conditions image d other) (same : Public s t size) :
    ∃ events x y, Done image c st env fpcr (stepBound image c) events x ∧ Done image d other alt fp (stepBound image c) events y := by
  obtain ⟨tiny,parse,status,validate,point,hash,compute,compress,reject⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny (st := st) image fpcr short
    obtain ⟨_,q,right⟩ := second.tiny (st := other) image fp short
    rw [← initial,← tiny] at q
    obtain ⟨e,x,y,l,r⟩ := same.exit p q left right
    exact ⟨e,x,y,l.weaken (shortBound _ _ _ _),r.weaken (shortBound _ _ _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,lp,a₁⟩ := first.validate image fpcr fit
  obtain ⟨_,rp,b₁⟩ := second.validate image fp fit
  rw [← initial,← validate] at rp
  obtain ⟨_,_,_,va,vb⟩ := validation_pair same a₁ b₁ one.validate two.validate env alt (prefixLength lp)
  obtain ⟨_,p₂,a₂⟩ := a₁.next lp va
  obtain ⟨_,q₂,b₂⟩ := b₁.next rp vb
  rw [← point] at q₂
  by_cases invalid : pointCode s ≠ 0
  · have badOther : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact invalid
    obtain ⟨_,pl,west⟩ := a₂.reject (st := st) image p₂ invalid
    obtain ⟨_,pr,east⟩ := b₂.reject (st := other) image q₂ badOther
    rw [← reject] at pr
    obtain ⟨_,_,_,x,y⟩ := same.exit pl pr west east
    exact ⟨_,_,_,x.weaken (invalidBound _ _ _ _),y.weaken (invalidBound _ _ _ _)⟩
  have good := not_not.mp invalid
  obtain ⟨_,p,a⟩ := a₂.parse p₂ good
  obtain ⟨_,q,b⟩ := b₂.parse q₂ (same.pointCode_eq.symm.trans good)
  rw [← parse] at q
  obtain ⟨_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (narrowed (same.parse a b))
  obtain ⟨_,v,i⟩ := a.next p pa0
  obtain ⟨_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases no : codeFor s ≠ 0
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact no
    obtain ⟨e,x,y,l,r⟩ := same.exit v w (i.failed (st := st) image no) (j.failed (st := other) image bad)
    exact ⟨e,x,y,l.weaken (rejectBound _ _ _ _),r.weaken (rejectBound _ _ _ _)⟩

  have ok := not_not.mp no
  obtain ⟨_,p₃,a₃⟩ := i.hash v ok
  obtain ⟨_,q₃,b₃⟩ := j.hash w (same.code.symm.trans ok)
  rw [← hash] at q₃
  obtain ⟨_,_,_,ha,hb⟩ := hash_pair same a₃ b₃ one.hash two.hash env alt fpcr fp (prefixLength p₃)
  obtain ⟨_,p₄,h⟩ := a₃.proceed p₃ one ha
  obtain ⟨_,q₄,k⟩ := b₃.proceed q₃ two hb
  rw [← compute] at q₄
  have hbound : hashBound image base s size = hashBound image base t size := by
    rw [hashBound,hashBound,same.stack_eq,same.areas]
  rw [← hbound] at q₄
  obtain ⟨_,_,_,lim,west,east⟩ :=
    opening_pair h.entry k.entry env alt (prefixLength p₄) same (h.link.trans k.link.symm)
  obtain ⟨_,p₃,aa⟩ := h.next p₄ one west lim
  obtain ⟨_,q₃,bb⟩ := k.next q₄ two east lim
  rw [← compress] at q₃
  exact same.encode one two p₃ q₃ aa bb

#print axioms paired

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
