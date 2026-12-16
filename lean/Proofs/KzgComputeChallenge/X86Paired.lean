import Proofs.KzgComputeChallenge.X86Finals
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop} {image : HashImage}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k : Nat} {es : Trace}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    {env : Environment c} {alt : Environment d}

structure Loaded (image : HashImage) (c : Invocation rom profile base s size) : Prop where
  validation : ValidationLoad c
  hash : HashLoad image c
  encode : EncodeLoad c
  checkEntry : X86.canonical (validateBase base) = true

theorem Public.legs (same : Public s t size) (base : Val) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ validateLeg base s = validateLeg base t ∧
    pointLeg base s = pointLeg base t ∧ hashLeg base s size = hashLeg base t size ∧
    encodeLeg base s = encodeLeg base t ∧ successLeg base s = successLeg base t ∧
    rejectLeg base s = rejectLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,validateLeg,pointLeg,hashLeg,encodeLeg,successLeg,rejectLeg,
    same.areas,same.stack,and_self]

private abbrev prefixLength (_ : Checked c env k es u) := es.length

private abbrev progressLength {xs : Record} (_ : Progress c env k xs u) := xs.length

private abbrev advancedLength {xs : Record} (_ : Advanced image c env k xs u) := xs.length

def budget (check hash encode : Nat) :=
  32 + 8 + parserBound + 8 + 8 + check + 8 + 16 + hash + 8 + encode + 8 + 16

private theorem shortBound (a b d : Nat) : 32 + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem parseBound (a b d : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem invalidBound (a b d : Nat) :
    32 + 8 + parserBound + 8 + 8 + a + 8 + 8 + 16 ≤ budget a b d := by unfold budget;omega

def stepBound (profile : Profile) := budget (validateBound profile) hashBound encodeBound

theorem paired (c : Invocation rom profile base s size) (d : Invocation rom profile base t size)
    (env : Environment c) (alt : Environment d)
    (l : Loaded image c) (r : Loaded image d) (same : Public s t size) :
    ∃ events x y, Done image c env (stepBound profile) events x ∧ Done image d alt (stepBound profile) events y := by
  obtain ⟨tiny,parse,status,validate,point,hash,encode,success,reject⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny short
    obtain ⟨_,q,right⟩ := second.tiny short
    rw [← initial,← tiny] at q
    obtain ⟨_,_,_,a,b⟩ := same.exit (p.prefix.start image) (q.prefix.start image) left right
    exact ⟨_,_,_,a.weaken (shortBound _ _ _),b.weaken (shortBound _ _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,p,a⟩ := first.parse fit
  obtain ⟨_,q,b⟩ := second.parse fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (same.parse a b)
  obtain ⟨_,v,i⟩ := a.next p pa0
  obtain ⟨_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases no : codeFor s ≠ 0
  · have other : codeFor t ≠ 0 := by rw [← same.code];exact no
    obtain ⟨_,_,_,west,east⟩ := same.exit (v.prefix.start image) (w.prefix.start image)
      (i.failed no) (j.failed other)
    exact ⟨_,_,_,west.weaken (parseBound _ _ _),east.weaken (parseBound _ _ _)⟩
  have ok := not_not.mp no
  have ok' := same.code.symm.trans ok
  obtain ⟨_,p₁,a₁⟩ := i.validate v l.checkEntry ok
  obtain ⟨_,q₁,b₁⟩ := j.validate w r.checkEntry ok'
  rw [← validate] at q₁
  have lp := p₁.prefix
  have rp := q₁.prefix
  obtain ⟨_,_,_,va,vb⟩ := validation_pair same a₁ b₁ l.validation r.validation env alt (progressLength lp)
  obtain ⟨_,p₂,a₂⟩ := a₁.next lp va
  obtain ⟨_,q₂,b₂⟩ := b₁.next rp vb
  rw [← point] at q₂
  by_cases invalid : pointCode s ≠ 0
  · have other : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact invalid
    obtain ⟨_,pl,west⟩ := a₂.reject p₂ invalid
    obtain ⟨_,pr,east⟩ := b₂.reject q₂ other
    rw [← reject] at pr
    obtain ⟨_,_,_,x,y⟩ := same.exit (pl.start image) (pr.start image) west east
    exact ⟨_,_,_,x.weaken (invalidBound _ _ _),y.weaken (invalidBound _ _ _)⟩
  have good := not_not.mp invalid
  obtain ⟨_,p₃,a₃⟩ := a₂.hash p₂ l.hash.target good
  obtain ⟨_,q₃,b₃⟩ := b₂.hash q₂ r.hash.target (same.pointCode_eq.symm.trans good)
  rw [← hash] at q₃
  obtain ⟨_,_,_,ha,hb⟩ := hash_pair same a₃ b₃ l.hash r.hash env alt (progressLength p₃)
  obtain ⟨_,p₄,a₄⟩ := a₃.next p₃ ha l.encode.entry
  obtain ⟨_,q₄,b₄⟩ := b₃.next q₃ hb r.encode.entry
  rw [← encode] at q₄
  obtain ⟨_,_,_,ea,eb⟩ := encoding_pair same a₄ b₄ l.encode r.encode env alt (advancedLength p₄)
  obtain ⟨_,p₅,a₅⟩ := a₄.next p₄ ea
  obtain ⟨_,q₅,b₅⟩ := b₄.next q₄ eb
  rw [← success] at q₅
  exact same.exit p₅ q₅ a₅ b₅

#print axioms paired
end Crypto.Kzg.ComputeChallenge.X86_64
