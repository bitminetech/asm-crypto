import Proofs.KzgComputeKzgProof.X86OpeningMap

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

/-- Static code, pool contents and linked child placement. -/
structure PointImage (rom : Region → Prop) (c : Context) (extra : Address → Prop) : Prop where
  tables : BatchInverse.X86_64.Inversion.Constants c.frame c.inv c.auth c.entry
  apart : Inversion.Separate c.req c.inv
  code : loaded (instructions c.adx) c.base c.entry
  rights : CodeAuthority (instructions c.adx) c.base c.auth
  pool : (Crypto.Kzg.FrMul.X86_64.poolRegion (BatchInverse.X86_64.Multiply.address c.inv)).base.toNat % 8 = 0
  size : Literal c.req c.frame c.count
  countValue : (view c.entry).read64 c.count = 4096#64
  subtraction : Fixed c (subRegion c)
  childCode : loaded (BatchInverse.X86_64.instructions c.adx) c.child c.entry
  childRights : CodeAuthority (BatchInverse.X86_64.instructions c.adx) c.child c.auth
  countRead : ∀ p, (Region.mk c.count 8).Contains p → canonical p = true ∧ c.auth.readable p
  subCode : loaded FrSub.x86Instructions c.sub c.entry
  subRights : CodeAuthority FrSub.x86Instructions c.sub c.auth
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true
  held : CodeHeld c.adx c.base (scope c extra)
  installation : ∀ j : Session c, j.rom = extra → ImageFacts j ∧ Placed rom j ∧ LinearCode j

end Crypto.Kzg.ProofImpl.X86_64

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.X86_64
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

end Crypto.Kzg.ComputeKzgProof.X86_64
