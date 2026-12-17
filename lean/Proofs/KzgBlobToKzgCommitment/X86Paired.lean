import Proofs.KzgBlobToKzgCommitment.X86Final
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size k : Nat} {es : Trace}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}
    {env : Environment c} {alt : Environment d}

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st other : TrustedSetup}

def budget (linear compression : Nat) :=
  32 + 8 + parserBound + 8 + 24 + linear + 8 + compression + 8 + 16

def stepBound := budget (G1Lincomb.X86_64.instructionBound 4096) finalBound

private theorem shortBound (x y : Nat) : 32 + 8 + 16 ≤ budget x y := by unfold budget;omega
private theorem rejectBound (x y : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget x y := by unfold budget;omega

theorem Public.legs (same : Public s t size) (base : Val) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ linearLeg base s size = linearLeg base t size ∧
    compressLeg base s = compressLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,linearLeg,compressLeg,same.areas,same.stack,and_self]

private abbrev prefixLength (_ : Checked c env k es u) := es.length

theorem paired (c : Invocation rom profile base s size) (d : Invocation rom profile base t size)
    (env : Environment c) (alt : Environment d)
    (one : Conditions c st) (two : Conditions d other) (same : Public s t size) :
    ∃ events x y, Done c st env stepBound events x ∧ Done d other alt stepBound events y := by
  obtain ⟨tiny,parse,status,linear,compress⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,first⟩ := c.starting env
  obtain ⟨_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,p,left⟩ := first.tiny (st := st) short
    obtain ⟨_,q,right⟩ := second.tiny (st := other) short
    rw [← initial,← tiny] at q
    obtain ⟨e,x,y,l,r⟩ := same.exit p q left right
    exact ⟨e,x,y,l.weaken (shortBound _ _),r.weaken (shortBound _ _)⟩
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
  by_cases ok : codeFor s = 0
  · obtain ⟨_,r,e⟩ := i.proceed v one ok
    obtain ⟨_,s₁,f⟩ := j.proceed w two (same.code.symm.trans ok)
    rw [← linear] at s₁
    have right := f.entry
    rw [← same.blob] at right
    obtain ⟨_,_,_,la,lb,bound,ra,rb⟩ :=
      linear_pair e.entry right same.areas same.stack_eq
    obtain ⟨_,pa,xa⟩ := realize_linear env (prefixLength r) one.placement e.entry e.intact la ra
    obtain ⟨_,pb,xb⟩ := realize_linear alt (prefixLength s₁) two.placement right f.intact lb rb
    rw [same.blob] at xb
    obtain ⟨_,x,g⟩ := e.next r one pa bound xa
    obtain ⟨_,y,h⟩ := f.next s₁ two pb bound xb
    rw [← compress] at y
    exact same.encode one two x y g h
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    obtain ⟨e,x,y,l,r⟩ := same.exit v w (i.failed (st := st) ok) (j.failed (st := other) bad)
    exact ⟨e,x,y,l.weaken (rejectBound _ _),r.weaken (rejectBound _ _)⟩

#print axioms paired
end Crypto.Kzg.BlobToKzgCommitment.X86_64
