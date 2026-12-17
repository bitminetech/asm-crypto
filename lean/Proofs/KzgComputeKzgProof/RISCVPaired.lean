import Proofs.KzgComputeKzgProof.RISCVFinal
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

variable {base : Addr} {s t u v : CPU} {size k : Nat} {es : Trace}
    {c : Invocation rom base s size} {d : Invocation rom base t size}
    {env : Environment rom base s size} {alt : Environment rom base t size} {m n : Machine}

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

theorem Public.legs (same : Public s t size) (base : Addr) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ decodeLeg base s = decodeLeg base t ∧
    pointLeg base s = pointLeg base t ∧ openingLeg base s = openingLeg base t ∧
    compressLeg base s = compressLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,decodeLeg,pointLeg,openingLeg,compressLeg,same.pointCode_eq,same.areas,and_self]

private abbrev prefixLength (_ : Checked c env k es m u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs d).symm)⟩

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size)
    (one : Conditions c st) (two : Conditions d other) (same : Public s t size) :
    ∃ events x y, Done c st env (stepBound c) events x ∧ Done d other alt (stepBound c) events y := by
  obtain ⟨tiny,parse,status,decoding,point,compute,compress⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,_,first⟩ := c.starting env
  obtain ⟨_,_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,_,p,left⟩ := first.tiny (st := st) short
    obtain ⟨_,_,q,right⟩ := second.tiny (st := other) short
    rw [← initial,← tiny] at q
    obtain ⟨e,x,y,l,r⟩ := same.exit p q left right
    exact ⟨e,x,y,l.weaken (shortBound _ _ _ _),r.weaken (shortBound _ _ _ _)⟩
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
  by_cases ok : codeFor s = 0
  · obtain ⟨_,_,r,e⟩ := i.proceed v one ok
    obtain ⟨_,_,s₁,f⟩ := j.proceed w two (same.code.symm.trans ok)
    rw [← decoding] at s₁
    obtain ⟨_,_,_,_,_,bound,la,lb⟩ :=
      decode_pair e.entry f.entry env alt (prefixLength r) (env.board.of_system r.system) r.state
        (alt.board.of_system s₁.system) s₁.state
        same.point same.areas same.stack_eq (e.link.trans f.link.symm)
    obtain ⟨_,_,p₁,x⟩ := e.next r la bound
    obtain ⟨_,_,q₁,y⟩ := f.next s₁ lb bound
    rw [← point] at q₁
    by_cases good : pointCode s = 0
    · obtain ⟨_,_,p₂,h⟩ := x.proceed p₁ one good
      obtain ⟨_,_,q₂,k⟩ := y.proceed q₁ two (same.pointCode_eq.symm.trans good)
      rw [← compute] at q₂
      obtain ⟨_,_,_,_,_,lim,west,east⟩ :=
        opening_pair h.entry k.entry env alt (prefixLength p₂) (env.board.of_system p₂.system) p₂.state
        (alt.board.of_system q₂.system) q₂.state same
      obtain ⟨_,_,p₃,aa⟩ := h.next p₂ one west lim
      obtain ⟨_,_,q₃,bb⟩ := k.next q₂ two east lim
      rw [← compress] at q₃
      exact same.encode one two p₃ q₃ aa bb
    · have bad : pointCode t ≠ 0 := by rw [← same.pointCode_eq];exact good
      obtain ⟨es,l,r,pl,qr⟩ := same.exit p₁ q₁ (x.failed (st := st) good) (y.failed (st := other) bad)
      exact ⟨es,l,r,pl.weaken (pointBound _ _ _ _),qr.weaken (pointBound _ _ _ _)⟩
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    obtain ⟨e,x,y,l,r⟩ := same.exit v w (i.failed (st := st) ok) (j.failed (st := other) bad)
    exact ⟨e,x,y,l.weaken (rejectBound _ _ _ _),r.weaken (rejectBound _ _ _ _)⟩

#print axioms paired
end Crypto.Kzg.ComputeKzgProof.RISCV64
