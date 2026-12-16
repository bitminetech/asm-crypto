import Proofs.KzgComputeChallenge.RISCVFinals
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop} {image : HashImage}

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {m n : Machine}

structure Loaded (image : HashImage) (c : Invocation rom base s size) : Prop where
  validation : ValidationLoad c
  hash : HashLoad image c
  encode : EncodeLoad c

theorem Public.legs (same : Public s t size) (base : Addr) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ validateLeg base s = validateLeg base t ∧
    pointLeg base s = pointLeg base t ∧ hashLeg base s size = hashLeg base t size ∧
    encodeLeg base s = encodeLeg base t ∧ successLeg base s = successLeg base t ∧
    rejectLeg base s = rejectLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,validateLeg,pointLeg,hashLeg,encodeLeg,successLeg,rejectLeg,
    same.areas,and_self]

private abbrev prefixLength (_ : Checked c env k es m u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs d).symm)⟩

private abbrev progressLength {xs : Record} (_ : Progress c env k xs m u) := xs.length

private abbrev advancedLength {xs : Record} (_ : Advanced image c env k xs m u) := xs.length

def budget (check hash encode : Nat) :=
  32 + 8 + parserBound + 8 + 8 + check + 8 + 16 + hash + 8 + encode + 8 + 16

private theorem shortBound (a b d : Nat) : 32 + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem parseBound (a b d : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget a b d := by unfold budget;omega
private theorem invalidBound (a b d : Nat) :
    32 + 8 + parserBound + 8 + 8 + a + 8 + 8 + 16 ≤ budget a b d := by unfold budget;omega

def stepBound := budget validateBound hashBound encodeBound

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size)
    (l : Loaded image c) (r : Loaded image d) (same : Public s t size) :
    ∃ events x y, Done image c env stepBound events x ∧ Done image d alt stepBound events y := by
  obtain ⟨tiny,parse,status,validate,point,hash,encode,success,reject⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,_,first⟩ := c.starting env
  obtain ⟨_,_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,_,p,left⟩ := first.tiny short
    obtain ⟨_,_,q,right⟩ := second.tiny short
    rw [← initial,← tiny] at q
    obtain ⟨_,_,_,a,b⟩ := same.exit (p.prefix.start image) (q.prefix.start image) left right
    exact ⟨_,_,_,a.weaken (shortBound _ _ _),b.weaken (shortBound _ _ _)⟩
  have fit := Nat.le_of_not_gt short
  obtain ⟨_,_,p,a⟩ := first.parse fit
  obtain ⟨_,_,q,b⟩ := second.parse fit
  rw [← initial,← parse] at q
  obtain ⟨_,_,_,_,_,pa0,pb0⟩ :=
    parse_pair (h := a.call) (args := a.args) (g := b.call) (other := b.args)

      (env := env) (alt := alt) (tick := prefixLength p)
      (board := env.board.of_system p.system) (initial := p.state)
      (bd := alt.board.of_system q.system) (init := q.state)
      (narrowed (same.parse a b))
  obtain ⟨_,_,v,i⟩ := a.next p pa0
  obtain ⟨_,_,w,j⟩ := b.next q pb0
  rw [← status] at w
  by_cases no : codeFor s ≠ 0
  · have other : codeFor t ≠ 0 := by rw [← same.code];exact no
    obtain ⟨_,_,_,west,east⟩ := same.exit (v.prefix.start image) (w.prefix.start image)
      (i.failed no) (j.failed other)
    exact ⟨_,_,_,west.weaken (parseBound _ _ _),east.weaken (parseBound _ _ _)⟩
  have ok := not_not.mp no
  have ok' := same.code.symm.trans ok
  obtain ⟨_,_,p₁,a₁⟩ := i.validate v ok
  obtain ⟨_,_,q₁,b₁⟩ := j.validate w ok'
  rw [← validate] at q₁
  have lp := p₁.prefix
  have rp := q₁.prefix
  obtain ⟨_,_,_,_,_,va,vb⟩ := validation_pair same a₁ b₁ l.validation r.validation env alt (progressLength lp)
    (env.board.of_system lp.system) (alt.board.of_system rp.system) lp.state rp.state
  obtain ⟨_,_,p₂,a₂⟩ := a₁.next lp va
  obtain ⟨_,_,q₂,b₂⟩ := b₁.next rp vb
  rw [← point] at q₂
  by_cases invalid : pointCode s ≠ 0
  · have other : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact invalid
    obtain ⟨_,_,pl,west⟩ := a₂.reject p₂ invalid
    obtain ⟨_,_,pr,east⟩ := b₂.reject q₂ other
    rw [← reject] at pr
    obtain ⟨_,_,_,x,y⟩ := same.exit (pl.start image) (pr.start image) west east
    exact ⟨_,_,_,x.weaken (invalidBound _ _ _),y.weaken (invalidBound _ _ _)⟩
  have good := not_not.mp invalid
  obtain ⟨_,_,p₃,a₃⟩ := a₂.hash p₂ good
  obtain ⟨_,_,q₃,b₃⟩ := b₂.hash q₂ (same.pointCode_eq.symm.trans good)
  rw [← hash] at q₃
  obtain ⟨_,_,_,_,_,ha,hb⟩ := hash_pair same a₃ b₃ l.hash r.hash env alt (progressLength p₃)
    (env.board.of_system p₃.system) (alt.board.of_system q₃.system) p₃.state q₃.state
  obtain ⟨_,_,p₄,a₄⟩ := a₃.next p₃ ha
  obtain ⟨_,_,q₄,b₄⟩ := b₃.next q₃ hb
  rw [← encode] at q₄
  obtain ⟨_,_,_,_,_,ea,eb⟩ := encoding_pair same a₄ b₄ l.encode r.encode env alt (advancedLength p₄)
    (env.board.of_system p₄.system) (alt.board.of_system q₄.system) p₄.state q₄.state
  obtain ⟨_,_,p₅,a₅⟩ := a₄.next p₄ ea
  obtain ⟨_,_,q₅,b₅⟩ := b₄.next q₄ eb
  rw [← success] at q₅
  exact same.exit p₅ q₅ a₅ b₅

#print axioms paired
end Crypto.Kzg.ComputeChallenge.RISCV64
