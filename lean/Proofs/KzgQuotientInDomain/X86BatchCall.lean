import Proofs.KzgQuotientInDomain.X86Isolate

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

variable {c : Context} {s t : Cpu} {es : List (Event)}

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Scratch)

theorem AtBatch.link (h : AtBatch c s)
    (pc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    BatchInverse.X86_64.Link (masked (nested c s)) := by
  have l := h.ready.layout
  have a := Scratch.link l.good (by change 8 ≤ 400;decide)
  have split := Scratch.split l.good (n := 328) (by change 328+8 ≤ 400;decide)
  have cell : ∀ j < 8, Region.Contains ⟨c.frame.low - 8#64,8⟩
      (s.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [h.sp]
    exact fun j hj => caller_region_contains_offset _ a.valid _ hj
  refine ⟨pc,fun j hj => h.ready.read _ (.inr (a.area l.good _ (cell j hj))),?_⟩
  intro j hj bad
  have ins := cell j hj
  have wr : (nested c s).frame.area.Contains (s.regs.get .rsp + BitVec.ofNat 64 j) ∨
      (nested c s).req.dest.Contains (s.regs.get .rsp + BitVec.ofNat 64 j) := bad.2
  rw [h.request] at wr
  rcases wr with stk | dst
  · change (Crypto.HMACSHA256.stackRegion (s.regs.get .rsp) 328).Contains _ at stk
    rw [h.sp] at stk ins
    exact split _ ⟨stk,ins⟩
  · exact l.apart _ (.inr (.inl (l.valid.inversePart _ dst))) (a.area l.good _ ins)

theorem AtBatch.resources (h : AtBatch c s)
    (canonicalData : (QuotientInDomain.batchCall c.req c.count).Canonical (view s))
    (live : s.ms = none) (pc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    BatchInverse.X86_64.Resources (masked (nested c s)) := by
  refine ⟨masked_ready h.admit,live,?_,?_⟩
  · intro x hx
    change x ∈ (masked (nested c s)).req.inputs (view (masked (nested c s)).entry) at hx
    rw [mask_inputs,h.request] at hx
    exact canonicalData x hx
  · exact h.link pc

theorem AtBatch.returned (h : AtBatch c s) (a : BatchRun (nested c s) t es) :
    c.Path s es t ∧ (QuotientInDomain.batchCall c.req c.count).outputs (view t) =
      BatchInverse.reference ((QuotientInDomain.batchCall c.req c.count).inputs (view s)) ∧
    Preserved c.req c.frame (view s) (view t) ∧
    (∀ p, ¬c.frame.callee.Contains p → ¬c.req.reciprocals.Contains p →
      (view t).cells p = (view s).cells p) := by
  have eq := a.stable
  rw [h.request] at eq
  refine ⟨?_,?_,h.ready.layout.batchEffect (p := c.count) h.space eq,?_⟩
  · have path := a.path
    change BatchInverse.X86_64.Context.Path (nested c s) s es t at path
    change BatchInverse.X86_64.Walk c.adx s.rip c.auth s es t at path
    rw [h.pc] at path
    exact .child path
  · rw [← h.request];exact a.result.output
  · exact fun p hp => eq p (mt (h.space.area.inside p) hp)

end Crypto.Kzg.QuotientInDomain.X86_64
