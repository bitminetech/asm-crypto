import Proofs.BlsHashToG2Point.ARMCursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

/-- Loader facts must hold for arbitrary mutable contents. No input, output
    or intermediate value is supplied by the loader. -/
structure LoaderView (l : Layout) (top : BitVec 64) (a s : Arm64.State) : Prop where
  access : Retained a.mem s.mem
  fixed : ∀ p, ¬l.buffer p → ¬(stackRegion top 2912).Contains p →
    s.mem.cells p = a.mem.cells p

structure Supply (l : Layout) (base top : BitVec 64) (a : Arm64.State) : Prop where
  room : Room l top 2912
  aligned : (top &&& 15#64 == 0#64) = true
  link : ∀ site : CallSite, (base + BitVec.ofNat 64 (site.offset + 4)).toNat % 4 = 0
  bufferRead : ∀ p, l.buffer p → a.mem.canRead p 1 = true
  bufferWrite : ∀ p, l.buffer p → a.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackRegion top 2912).Contains p → a.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion top 2912).Contains p → a.mem.canWrite p 1 = true
  image : ∀ s, LoaderView l top a s → (imageAt base .wrapper).CodeLoaded s.mem
  children : ∀ (i : Phase) (active : 0 < i.remaining) (s : Arm64.State), LoaderView l top a s →
    s.pc = base + BitVec.ofInt 64 (site i active).delta → s.sp = top → s.readReg64 .lr = base + BitVec.ofNat 64 ((site i active).offset + 4) →
    i.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) → installed l (base + BitVec.ofInt 64 (site i active).delta) s i

variable {l : Layout} {base top : BitVec 64} {a s t u v : Arm64.State} {i : Phase} {e f : List InstructionObservation} {active : 0 < i.remaining}

theorem loader (f : Footprint l top 2912 a.mem s.mem i) : LoaderView l top a s :=
  ⟨f.access,f.outside⟩

theorem Supply.ready (g : Supply l base top a) (f : Footprint l top 2912 a.mem s.mem i) (live : s.status = .Running) :
    ReadyToBranch base s :=
  ⟨g.image s (loader f),live⟩

theorem Supply.request (g : Supply l base top a) (h : AtEntry l base top a i active s) :
    Request l (base + BitVec.ofInt 64 (site i active).delta) i s := by
  refine ⟨?_,g.children i active s (loader h.frame) h.pc h.stack h.link h.operands,
    h.operands,h.data⟩
  refine ⟨?_,h.pc,?_,?_,h.live,?_,?_,?_,?_⟩
  · rw [h.stack]; exact g.room
  · rw [Arm64.State.spAligned,h.stack]; exact g.aligned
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

end Crypto.BlsHashToG2Point.ARM64.Stages
