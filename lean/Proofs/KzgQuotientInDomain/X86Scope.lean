import Proofs.KzgQuotientInDomain.X86Suffix

namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (Wrapper multiplyAddress mulInstructions linkedOne)
open Crypto.Kzg.FrInverse.Qualified (x86Prefix)
open Crypto.Kzg.BatchInverse.X86_64 (power)
open Crypto.Kzg.Domain.Qualified.X86_64 (scope)

set_option maxRecDepth 20000
set_option maxHeartbeats 2300000

def codeBytes (c : Context) (p : Val) :=
  (∃ j < byteLength (instructions c.adx), p = c.base + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength FrAdd.x86Instructions, p = c.add + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength FrSub.x86Instructions, p = c.sub + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength (BatchInverse.X86_64.instructions c.adx), p = c.child + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength x86Prefix, p = c.inv + BitVec.ofNat 64 j) ∨
  (∃ (r : Wrapper) (j : Nat), j < byteLength r.bytes ∧
    p = r.address (power c.adx c.child) + BitVec.ofNat 64 j) ∨
  (∃ j < byteLength mulInstructions, p = multiplyAddress (power c.adx c.child) + BitVec.ofNat 64 j)

def Context.scope (c : Context) : BorrowScope where
  shared p := c.req.shared p ∨ c.imageCell p ∨ codeBytes c p ∨
    (BatchInverse.X86_64.Inversion.exponent c.inv).Contains p ∨
    (linkedOne (BatchInverse.X86_64.Inversion.powerAt c.inv)).Contains p ∨
    (Crypto.Kzg.FrMul.X86_64.poolRegion (multiplyAddress (BatchInverse.X86_64.Inversion.powerAt c.inv))).Contains p ∨
    (⟨c.count,8⟩ : Region).Contains p ∨ (⟨c.entry.regs.get .rsp,8⟩ : Region).Contains p
  exclusive p := c.frame.area.Contains p ∨ c.req.writable p

theorem Context.held (c : Context) : CodeHeld c.adx c.base c.scope := by
  have go : ∀ p, codeBytes c p → c.scope.protected p := fun _ hp => .inl (.inr (.inr (.inl hp)))
  refine ⟨fun j hj => go _ (.inl ⟨j,hj,rfl⟩),?_,fun j hj => go _ (.inr (.inl ⟨j,hj,rfl⟩)),
    fun j hj => go _ (.inr (.inr (.inl ⟨j,hj,rfl⟩)))⟩
  constructor
  · exact fun j hj => go _ (.inr (.inr (.inr (.inl ⟨j,hj,rfl⟩))))
  · exact fun j hj => go _ (.inr (.inr (.inr (.inr (.inl ⟨j,hj,rfl⟩)))))
  · exact fun r j hj => go _ (.inr (.inr (.inr (.inr (.inr (.inl ⟨r,j,hj,rfl⟩))))))
  · exact fun j hj => go _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨j,hj,rfl⟩))))))

variable {c : Context} {s t : Cpu}

theorem Dispatched.own (h : Dispatched c s) (p : Val) (hp : (scope c.profile c.domain s).exclusive p) :
    c.scope.exclusive p := Or.imp (h.frame_in p) (h.table_in p) hp

theorem Dispatched.cover (h : Dispatched c s) (p : Val) (hp : (scope c.profile c.domain s).protected p) :
    c.scope.protected p := by
  rcases hp with ⟨r,hr,hit⟩ | owned
  · rw [h.fixed] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact .inr (.inl (h.active.ready.layout.good.inside 392 8 (by change 392+8 ≤ 520;decide) p hit))
    exact .inl (.inr (.inl ⟨r,hr,hit⟩))
  · exact .inr (h.own p owned)

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  inputs : Inputs c
  domain : DomainImage c
  link : Link c
  rights : ScopedAuthority c.scope c.auth
  separate : ∀ p, c.scope.exclusive p → ¬c.scope.shared p

theorem Resources.dispatched (r : Resources c) : Dispatched c (callee c) :=
  r.ready.dispatch r.live r.domain.execute

end Crypto.Kzg.QuotientInDomain.X86_64
