import Proofs.KzgComputeKzgProof.X86OpeningImage
import Proofs.KzgComputeBlobKzgProof.X86OpeningMap

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

def OpeningLoaded (c : Invocation rom profile base s size) : Prop :=
  ∀ u, SameImage rom profile base s u → OpeningArgs base s u size →
    Crypto.Kzg.ProofImpl.X86_64.PointImage rom (openingContext c u) (openingROM c u)

variable (h : AtCall c u) (a : OpeningArgs base s u size)

include h a in
theorem opening_apart (p : Address) :
    (openingScope c u).exclusive p → ¬(openingScope c u).shared p := by
  intro own shared
  rcases shared with data | ext | link
  · have l := opening_layout h a
    exact own.elim (l.apart p (.inl data)) (l.valid.fixed p data)
  · exact ext.2 own
  · rcases own with stk | work
    · exact opening_separate h p ⟨stk,h.incoming_inside p link⟩
    · rw [opening_request a] at work
      exact c.mapping.stackStorage p ⟨h.parent.link_inside h.stack p link,h.ready.opening_writes p work⟩

include h a in
theorem opening_ready (l : Crypto.Kzg.ProofImpl.X86_64.PointImage rom (openingContext c u) (openingROM c u)) :
    Crypto.Kzg.ProofImpl.X86_64.Ready (openingContext c u) (openingContext c u).entry := by
  have route := opening_route h a
  refine {
    layout := opening_layout h a
    tables := l.tables
    apart := l.apart
    code := l.code
    rights := l.rights
    read := ?_
    write := ?_
    pool := l.pool
    size := l.size
    countValue := l.countValue
    subtraction := l.subtraction
    childCode := l.childCode
    childRights := l.childRights
    countRead := l.countRead
    subCode := l.subCode
    subRights := l.subRights
  }
  · intro p hit
    have held : (openingScope c u).protected p := by
      rcases hit with (data | work) | stk
      · exact .inl (.inl data)
      · exact .inr (.inr work)
      · exact .inr (.inl stk)
    exact c.readable p (route.protects p held)
  · intro p hit
    have w := c.writable p (route.exclusive p hit)
    exact ⟨w.1,w.2,hit⟩

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
