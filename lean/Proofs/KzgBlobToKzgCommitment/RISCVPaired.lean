import Proofs.KzgBlobToKzgCommitment.RISCVFinal
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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

def budget (linear compression : Nat) :=
  32 + 8 + parserBound + 8 + 24 + linear + 8 + compression + 8 + 16

def stepBound := budget (G1Lincomb.RISCV64.instructionBound 4096) finalBound

private theorem shortBound (x y : Nat) : 32 + 8 + 16 ≤ budget x y := by unfold budget;omega
private theorem rejectBound (x y : Nat) : 32 + 8 + parserBound + 8 + 16 ≤ budget x y := by unfold budget;omega

theorem Public.legs (same : Public s t size) (base : Addr) :
    tinyLeg base s = tinyLeg base t ∧ parseLeg base s = parseLeg base t ∧
    statusLeg base s = statusLeg base t ∧ linearLeg base s size = linearLeg base t size ∧
    compressLeg base s = compressLeg base t := by
  simp only [tinyLeg,parseLeg,statusLeg,linearLeg,compressLeg,same.areas,and_self]

private abbrev prefixLength (_ : Checked c env k es m u) := es.length

private theorem narrowed {c d : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c d) :
    Crypto.Kzg.BlobToPoly.RISCV64.SamePublic c.borrowed d.borrowed :=
  ⟨same.stack,same.output,same.input,same.countPointer,same.count,same.link,
   (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs c).trans (same.encodings.trans (Crypto.Kzg.BlobToPoly.RISCV64.borrowed_inputs d).symm)⟩

theorem paired (c : Invocation rom base s size) (d : Invocation rom base t size)
    (env : Environment rom base s size) (alt : Environment rom base t size)
    (one : Conditions c st) (two : Conditions d other) (same : Public s t size) :
    ∃ events x y, Done c st env stepBound events x ∧ Done d other alt stepBound events y := by
  obtain ⟨tiny,parse,status,linear,compress⟩ := same.legs base
  have initial := same.begin c d
  obtain ⟨_,_,first⟩ := c.starting env
  obtain ⟨_,_,second⟩ := d.starting alt
  by_cases short : size < required
  · obtain ⟨_,_,p,left⟩ := first.tiny (st := st) short
    obtain ⟨_,_,q,right⟩ := second.tiny (st := other) short
    rw [← initial,← tiny] at q
    obtain ⟨e,x,y,l,r⟩ := same.exit p q left right
    exact ⟨e,x,y,l.weaken (shortBound _ _),r.weaken (shortBound _ _)⟩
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
    rw [← linear] at s₁
    have right := f.entry
    rw [← same.blob] at right
    obtain ⟨_,_,_,la,lb,bound,ra,rb⟩ :=
      bounded_pair e.entry right same.areas same.stack_eq
    obtain ⟨_,_,pa,xa⟩ := realize_linear env (prefixLength r) (env.board.of_system r.system) r.state one.placement e.entry e.intact la ra
    obtain ⟨_,_,pb,xb⟩ := realize_linear alt (prefixLength s₁) (alt.board.of_system s₁.system) s₁.state two.placement right f.intact lb rb
    rw [same.blob] at xb
    obtain ⟨_,_,x,g⟩ := e.next r pa bound xa
    obtain ⟨_,_,y,h⟩ := f.next s₁ pb bound xb
    rw [← compress] at y
    exact same.encode one two x y g h
  · have bad : codeFor t ≠ 0 := by rw [← same.code];exact ok
    obtain ⟨e,x,y,l,r⟩ := same.exit v w (i.failed (st := st) ok) (j.failed (st := other) bad)
    exact ⟨e,x,y,l.weaken (rejectBound _ _),r.weaken (rejectBound _ _)⟩

#print axioms paired
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
