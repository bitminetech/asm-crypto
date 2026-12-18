import Proofs.BlsHashToG2Point.X86Cursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

/-- Loader facts must hold for arbitrary mutable contents. No input, output
    or intermediate value is supplied by the loader. -/
structure LoaderView (l : Layout) (top : BitVec 64) (a s : Cpu) : Prop where
  access : Retained (byteView a.mem) (byteView s.mem)
  fixed : ∀ p, ¬l.buffer p → ¬(stackRegion top 2752).Contains p →
    (byteView s.mem).cells p = (byteView a.mem).cells p

structure Supply (l : Layout) (base top : BitVec 64) (auth : Authority) (a : Cpu) : Prop where
  room : Room l top 2752
  aligned : (top - 8#64).toNat % 16 = 8
  link : ∀ site : CallSite, canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true
  bufferRead : ∀ p, l.buffer p → canonical p = true ∧ auth.readable p
  bufferWrite : ∀ p, l.buffer p → canonical p = true ∧ auth.writable p
  stackRead : ∀ p, (stackRegion top 2752).Contains p → canonical p = true ∧ auth.readable p
  stackWrite : ∀ p, (stackRegion top 2752).Contains p → canonical p = true ∧ auth.writable p
  target : ∀ site : CallSite, canonical (site.target hasADX base) = true
  reject : canonical (base + 278#64) = true
  code : CodeAuthority (instructions hasADX) base auth
  image : ∀ s, LoaderView l top a s → loaded (instructions hasADX) base s
  children : ∀ (i : Phase) (active : 0 < i.remaining) (s : Cpu), LoaderView l top a s →
    s.rip = (site i active).target hasADX base → s.regs.get .rsp = (top - 8#64) → s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 ((site i active).offset + 5) →
    i.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx) → installed l ((site i active).target hasADX base) auth s i

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining}

omit [FeatureProfile] in
theorem loader (f : Footprint l top 2752 (byteView a.mem) (byteView s.mem) i) : LoaderView l top a s :=
  ⟨f.access,f.outside⟩

theorem Supply.ready (g : Supply l base top auth a) (f : Footprint l top 2752 (byteView a.mem) (byteView s.mem) i) (live : s.ms = none) :
    ReadyToBranch hasADX base auth s :=
  ⟨g.image s (loader f),g.code,live,g.reject⟩

theorem Supply.request (g : Supply l base top auth a) (h : AtEntry l base top a i active s) :
    Request l ((site i active).target hasADX base) auth i s := by
  refine ⟨?_,g.children i active s (loader h.frame) h.pc h.stack h.link h.operands,
    h.operands,h.data⟩
  refine ⟨?_,h.pc,?_,?_,h.live,?_,?_,?_,?_⟩
  · rw [h.stack]; exact g.room.below (by decide : 8+2744 ≤ 2752)
  · rw [h.stack]; exact g.aligned
  · rw [h.link]; exact g.link _
  · exact g.bufferRead
  · exact g.bufferWrite
  · rw [h.stack]
    exact fun p hit => g.stackRead p (g.room.split_stack (by decide : 8+2744 ≤ 2752) p hit)
  · rw [h.stack]
    exact fun p hit => g.stackWrite p (g.room.split_stack (by decide : 8+2744 ≤ 2752) p hit)

theorem Supply.push (g : Supply l base top auth a) (h : Cursor l base top a i s) :
    LinkAccess auth s := by
  rintro p ⟨j,hj,rfl⟩
  change canonical (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
  rw [h.stack]
  have small := g.room.narrow (by decide : 8 ≤ 2752)
  exact g.stackWrite _ (g.room.sub (by decide : 8 ≤ 2752)
    (Crypto.ARM64.Imported.caller_region_contains_offset _ small.stack j hj))

#print axioms loader
#print axioms Supply.ready
#print axioms Supply.request
#print axioms Supply.push

end Crypto.BlsHashToG2Point.X86_64.Stages
