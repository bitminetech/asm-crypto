import Proofs.BlsHashToG2Point.RISCVCursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.RISCV64 (CodeGrants)

/-- Loader facts must hold for arbitrary mutable contents. No input, output
    or intermediate value is supplied by the loader. -/
structure LoaderView (l : Layout) (top : BitVec 64) (a s : CPU) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.buffer p → ¬(stackRegion top 2976).Contains p →
    s.mem.cells p = a.mem.cells p

structure Supply (l : Layout) (base top : BitVec 64) (sc : BorrowScope) (a : CPU) : Prop where
  room : Room l top 2976
  aligned : top.toNat % 16 = 0
  link : ∀ site : CallSite, (base + BitVec.ofNat 64 (site.offset + 4)).toNat % 2 = 0
  bufferRead : ∀ p, l.buffer p → a.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → a.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackRegion top 2976).Contains p → a.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion top 2976).Contains p → a.mem.canWrite p 1 = true
  image : ∀ s, LoaderView l top a s → CodeLoadedAt base s
  code : ∀ s, LoaderView l top a s → CodeGrants riscvInstructions base s
  children : ∀ (i : Phase) (active : 0 < i.remaining) (s : CPU), LoaderView l top a s →
    s.pc = base + BitVec.ofInt 64 (site i active).delta → s.reg 2 = top → s.reg 1 = base + BitVec.ofNat 64 ((site i active).offset + 4) →
    i.Operands l (s.reg 10) (s.reg 11) (s.reg 12) → installed l (base + BitVec.ofInt 64 (site i active).delta) sc s i

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {a s t u v : CPU} {i : Phase} {e f : List (List Access)} {active : 0 < i.remaining}

theorem loader (f : Footprint l top 2976 a.mem s.mem i) : LoaderView l top a s :=
  ⟨f.access,f.outside⟩

theorem Supply.ready (g : Supply l base top sc a) (f : Footprint l top 2976 a.mem s.mem i) :
    ReadyToBranch base s :=
  ⟨g.image s (loader f),g.code s (loader f)⟩

theorem Supply.request (g : Supply l base top sc a) (h : AtEntry l base top a i active s) :
    Request l (base + BitVec.ofInt 64 (site i active).delta) sc i s := by
  refine ⟨?_,g.children i active s (loader h.frame) h.pc h.stack h.link h.operands,
    h.operands,h.data⟩
  refine ⟨?_,h.pc,?_,?_,?_,?_,?_,?_⟩
  · rw [h.stack]; exact g.room
  · rw [h.stack]; exact g.aligned
  · rw [h.link]; exact g.link _
  · exact fun p hit => h.frame.access.reads p 1 (g.bufferRead p hit)
  · intro p hit
    rw [h.frame.access.write]
    exact g.bufferWrite p hit
  · rw [h.stack]
    exact fun p hit => h.frame.access.reads p 1 (g.stackRead p hit)
  · rw [h.stack]
    intro p hit
    rw [h.frame.access.write]
    exact g.stackWrite p hit

#print axioms loader
#print axioms Supply.ready
#print axioms Supply.request

end Crypto.BlsHashToG2Point.RISCV64.Stages
