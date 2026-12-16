import Proofs.KzgComputeChallenge.ARMFinals
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop} {image : HashImage}

open Arm64 (State)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)

variable {base : Word} {s t u v : State} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {fpcr : BitVec 32} {fp : BitVec 32}

structure Loaded (image : HashImage) (c : Invocation rom base s size) : Prop where
  validation : ValidationLoad c
  hash : HashLoad image c
  encode : EncodeLoad c

theorem Public.legs (same : Public s t size) (base : Word) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ validateLeg base s = validateLeg base t ∧
    pointLeg base s = pointLeg base t ∧ hashLeg base s size = hashLeg base t size ∧
    encodeLeg base s = encodeLeg base t ∧ successLeg base s = successLeg base t ∧
    rejectLeg base s = rejectLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,validateLeg,pointLeg,hashLeg,encodeLeg,successLeg,rejectLeg,
    same.areas,same.stack_eq,same.code,same.pointCode_eq,and_self]

private abbrev prefixLength (_ : Checked c env fpcr k es u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.ARM64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.ARM64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.ARM64.borrowed_inputs d).symm)⟩

private abbrev progressLength {xs : Record} (_ : Progress c env fpcr k xs u) := xs.length

private abbrev advancedLength {xs : Record} (_ : Advanced image c env fpcr k xs u) := xs.length

def budget (check hash encode : Nat) :=
  32 + 8 + parserBound + 8 + 8 + check + 8 + 16 + hash + 8 + encode + 8 + 16

private theorem shortBound (a b d : Nat) : 32 + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem parseBound (a b d : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem invalidBound (a b d : Nat) :
    32 + 8 + parserBound + 8 + 8 + a + 8 + 8 + 16 ≤ budget a b d := by unfold budget;omega

noncomputable def stepBound (image : HashImage) (base : Word) (s : State) (size : Nat) :=
  budget validateBound (hashBound image base s size) encodeBound

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size) (fpcr : BitVec 32) (fp : BitVec 32)
    (l : Loaded image c) (r : Loaded image d) (same : Public s t size) :
    ∃ events x y, Done image c env fpcr (stepBound image base s size) events x ∧ Done image d alt fp (stepBound image base s size) events y := by
  obtain ⟨tiny,parse,status,validate,point,hash,encode,success,reject⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny image fpcr short
    obtain ⟨_,q,right⟩ := second.tiny image fp short
    rw [← initial,← tiny] at q
    obtain ⟨_,_,_,a,b⟩ := same.exit (p.prefix.start image) (q.prefix.start image) left right
    exact ⟨_,_,_,a.weaken (shortBound _ _ _),b.weaken (shortBound _ _ _)⟩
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
  by_cases no : codeFor s ≠ 0
  · have other : codeFor t ≠ 0 := by rw [← same.code];exact no
    obtain ⟨_,_,_,west,east⟩ := same.exit (v.prefix.start image) (w.prefix.start image)
      (i.failed image no) (j.failed image other)
    exact ⟨_,_,_,west.weaken (parseBound _ _ _),east.weaken (parseBound _ _ _)⟩
  have ok := not_not.mp no
  have ok' := same.code.symm.trans ok
  obtain ⟨_,p₁,a₁⟩ := i.validate v ok
  obtain ⟨_,q₁,b₁⟩ := j.validate w ok'
  rw [← validate] at q₁
  have lp := p₁.prefix
  have rp := q₁.prefix
  obtain ⟨_,_,_,va,vb⟩ := validation_pair same a₁ b₁ l.validation r.validation env alt (progressLength lp)
  obtain ⟨_,p₂,a₂⟩ := a₁.next lp va
  obtain ⟨_,q₂,b₂⟩ := b₁.next rp vb
  rw [← point] at q₂
  by_cases invalid : pointCode s ≠ 0
  · have other : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact invalid
    obtain ⟨_,pl,west⟩ := a₂.reject image p₂ invalid
    obtain ⟨_,pr,east⟩ := b₂.reject image q₂ other
    rw [← reject] at pr
    obtain ⟨_,_,_,x,y⟩ := same.exit (pl.start image) (pr.start image) west east
    exact ⟨_,_,_,x.weaken (invalidBound _ _ _),y.weaken (invalidBound _ _ _)⟩
  have good := not_not.mp invalid
  obtain ⟨_,p₃,a₃⟩ := a₂.hash p₂ good
  obtain ⟨_,q₃,b₃⟩ := b₂.hash q₂ (same.pointCode_eq.symm.trans good)
  rw [← hash] at q₃
  obtain ⟨_,_,_,ha,hb⟩ := hash_pair same a₃ b₃ l.hash r.hash env alt fpcr fp (progressLength p₃)
  obtain ⟨_,p₄,a₄,vl⟩ := a₃.next p₃ ha
  obtain ⟨_,q₄,b₄,vr⟩ := b₃.next q₃ hb
  rw [← encode] at q₄
  have hbound : hashBound image base s size = hashBound image base t size := by
    rw [hashBound,hashBound,same.stack_eq,same.areas]
  rw [← hbound] at q₄
  obtain ⟨_,_,_,ea,eb⟩ := encoding_pair same a₄ b₄ l.encode r.encode env alt fpcr fp (advancedLength p₄)
  obtain ⟨_,p₅,a₅⟩ := a₄.next p₄ ea vl
  obtain ⟨_,q₅,b₅⟩ := b₄.next q₄ eb vr
  rw [← success] at q₅
  exact same.exit p₅ q₅ a₅ b₅

#print axioms paired
end Crypto.Kzg.ComputeChallenge.ARM64
