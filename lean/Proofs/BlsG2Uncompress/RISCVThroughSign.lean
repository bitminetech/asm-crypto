import Proofs.BlsG2Uncompress.RISCVSignEntry
import Proofs.BlsG2Uncompress.RISCVSignCall

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (Region)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (stepBound)
open Crypto.BlsFpFromBytes.StandardRISCV64 (stack_sub)

variable {x : Element} {y : Nat × Nat}

structure Signed (base : Addr) (s t : CPU) (x : Element) (y : Nat × Nat) : Prop where
  pc : t.pc = base + 0x186#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  work : WorkFrame s s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  root : (readFp2 t.mem (s.reg 2#5 + 96#64)).bytes = packed y
  sign : t.mem.read64 (s.reg 2#5 + 384#64) = BlsFp2SignBit.reference (packed y).c0 (packed y).c1
  valid : Crypto.BlsG2Neg.ValidCoordinate x
  canonical : Crypto.BlsG2Neg.ValidCoordinate (packed y)

inductive SignStep (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {head body t} (start : Replay base s head (signEntry base s))
      (call : SignCall (signPC base) (signEntry base s) body t) : SignStep base s (head ++ body) t

theorem SignCall.memory (call : SignCall (signPC base) (signEntry base a) events t)
    (anchors : Anchored s a) (limits : FrameLimits s) :
    WorkFrame s a t ∧ ∀ off, off + 96 ≤ 384 →
      readFp2 t.mem (s.reg 2#5 + BitVec.ofNat 64 off) = readFp2 a.mem (s.reg 2#5 + BitVec.ofNat 64 off) := by
  obtain ⟨sp, _, dst, _, mem⟩ := sign_arguments base a
  have preserves (p : Addr)
      (lo : ¬(Region.mk (s.reg 2#5 - 528#64) 528).Contains p)
      (hi : ¬(Region.mk (s.reg 2#5 + 384#64) 8).Contains p) :
      t.mem.cells p = a.mem.cells p := by
    rw [← mem]
    apply call.outside
    rintro (out | spill)
    · change (Region.mk ((signEntry base a).reg 11#5) 8).Contains p at out
      rw [dst, anchors.stack] at out
      exact hi out
    · change (Region.mk ((signEntry base a).reg 2#5 - 528#64) 528).Contains p at spill
      rw [sp, anchors.stack] at spill
      exact lo spill
  refine ⟨fun p away => preserves p (outside_stack limits away 528 (by decide))
    (outside_slot limits away 384 8 (by decide)), ?_⟩
  intro off fits
  apply limits.read off (by omega)
  intro p lower upper
  have room := limits.below
  have below : (s.reg 2#5 - 528#64).toNat = (s.reg 2#5).toNat - 528 := stack_sub 528 (by omega)
  have above : (s.reg 2#5 + 384#64).toNat = (s.reg 2#5).toNat + 384 := limits.plus 384 (by decide)
  apply preserves
  · simp only [Region.Contains, below]; omega
  · simp only [Region.Contains, above]; omega

theorem SignStep.effect (path : SignStep base a events t) (h : AfterRoot base s a x)
    (ok : rootChoice x = some y) (limits : FrameLimits s) : Signed base s t x y := by
  cases path with
  | run start call =>
    obtain ⟨_, src, dst, link, mem⟩ := sign_arguments base a
    have stable := start.stable.trans call.stable
    obtain ⟨work, keep⟩ := call.memory h.anchors limits
    have xeq : readFp2 t.mem (s.reg 2#5) = readFp2 a.mem (s.reg 2#5) := by
      simpa only [BitVec.add_zero] using keep 0 (by decide)
    have yeq : readFp2 t.mem (s.reg 2#5 + 96#64) = readFp2 a.mem (s.reg 2#5 + 96#64) := keep 96 (by decide)
    refine ⟨call.pc.trans link, h.ready.advance stable, (h.anchors.enter .sign base).trans call.anchors,
      h.stable.trans stable, h.fixed.trans (Fixed.trans (start.fixed h.ready.image) call.fixed),
      h.work.trans work, by rw [xeq, h.value], by rw [yeq, h.root _ ok], ?_, h.valid,
      ARM64.packed_root_valid (a := rhs x) ok⟩
    have value := call.word
    rw [dst, src, mem, h.anchors.stack] at value
    have low := congrArg Element.c0 (h.root y ok)
    have high := congrArg Element.c1 (h.root y ok)
    rw [← low, ← high]
    exact value

theorem sign_step_paired (ha : AfterRoot base s a x) (hb : AfterRoot base t b x)
    (roomA : SignRoom base s) (roomB : SignRoom base t)
    (limitsA : FrameLimits s) (limitsB : FrameLimits t)
    (sp : s.reg 2#5 = t.reg 2#5) (ok : rootChoice x = some y) :
    ∃ ev u v, ev.length ≤ 5 + stepBound ∧ SignStep base a ev u ∧ SignStep base b ev v ∧
      Signed base s u x y ∧ Signed base t v x y := by
  have posa : a.pc = base + 0x17e#64 := by rw [ha.pc, ok]; rfl
  have posb : b.pc = base + 0x17e#64 := by rw [hb.pc, ok]; rfl
  obtain ⟨head, bound, pa, pb⟩ := invoke_paired .sign a b posa posb ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants
  obtain ⟨ca, ea⟩ := ha.sign_resources roomA ok
  obtain ⟨cb, eb⟩ := hb.sign_resources roomB ok
  obtain ⟨spa, srca, dsta, ra, _⟩ := sign_arguments base a
  obtain ⟨spb, srcb, dstb, rb, _⟩ := sign_arguments base b
  have stack := ha.anchors.stack.trans (sp.trans hb.anchors.stack.symm)
  obtain ⟨mid, u, v, n, left, right⟩ := sign_call_pair ca cb
    (by rw [ea, eb, spa, spb, stack]) (by rw [ea, eb, srca, srcb, stack])
    (by rw [ea, eb, dsta, dstb, stack]) (by rw [ea, eb, ra, rb])
  rw [ea] at left
  rw [eb] at right
  have first := SignStep.run pa left
  have last := SignStep.run pb right
  exact ⟨_, u, v, by rw [List.length_append]; exact Nat.add_le_add bound n,
    first, last, first.effect ha ok limitsA, last.effect hb ok limitsB⟩

#print axioms SignCall.memory
#print axioms SignStep.effect
#print axioms sign_step_paired

end Crypto.BlsG2Uncompress.RISCV64
