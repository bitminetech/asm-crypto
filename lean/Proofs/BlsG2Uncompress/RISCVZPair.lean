import Proofs.BlsG2Uncompress.RISCVZValues
import Proofs.BlsG2Uncompress.RISCVThroughSign

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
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


open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG2Neg (Point)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {x : Element} {y : Nat × Nat}

theorem FrameLimits.advance (limits : FrameLimits s) (stack : t.reg 2#5 = s.reg 2#5) :
    FrameLimits t := by
  constructor
  · rw [stack]; exact limits.below
  · rw [stack]; exact limits.above

structure OutputReady (base : Addr) (s t : CPU) (x : Element) (y : Nat × Nat) : Prop where
  pc : t.pc = base + 0x1bc#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  work : WorkFrame s s t
  point : readPoint t.mem (s.reg 2#5) = (⟨x, packed y, one⟩ : Point)
  root : (readFp2 t.mem (s.reg 2#5 + 96#64)).bytes = packed y
  sign : t.mem.read64 (s.reg 2#5 + 384#64) = BlsFp2SignBit.reference (packed y).c0 (packed y).c1
  valid : Crypto.BlsG2Neg.ValidCoordinate x
  canonical : Crypto.BlsG2Neg.ValidCoordinate (packed y)

theorem Signed.store (h : Signed base s a x y) (z : ZAccess base a) (limits : FrameLimits s)
    (run : Replay base a events (zStored a)) : OutputReady base s (zStored a) x y := by
  have room := limits.advance h.anchors.stack
  have close := z.exit h.pc
  have keep (off : Nat) (fits : off + 96 ≤ 192) :
      readFp2 (zStored a).mem (s.reg 2#5 + BitVec.ofNat 64 off) =
        readFp2 a.mem (s.reg 2#5 + BitVec.ofNat 64 off) := by
    apply limits.read off (by omega)
    intro p _ endPos
    apply z.outside h.pc room
    rw [h.anchors.stack]
    omega
  have low : readFp2 (zStored a).mem (s.reg 2#5) = readFp2 a.mem (s.reg 2#5) := by
    simpa only [BitVec.add_zero] using keep 0 (by decide)
  have high : (readFp2 (zStored a).mem (s.reg 2#5 + 96#64)).bytes = packed y :=
    (congrArg BlsFp2Add.Coefficients.bytes (keep 96 (by decide))).trans h.root
  refine ⟨close.1, h.ready.advance run.stable, h.anchors.trans close.2, h.stable.trans run.stable,
    h.fixed.trans (run.fixed h.ready.image), h.work.trans ?_, ?_, high, ?_, h.valid, h.canonical⟩
  · intro p away
    apply z.outside h.pc room
    rw [h.anchors.stack]
    unfold outsideWork at away
    omega
  · have last := z.z_value h.pc room
    rw [h.anchors.stack] at last
    rw [readPoint, low, h.value, high, last]
  · rw [← h.sign]
    apply read64_eq_of_cells
    intro i
    apply z.outside h.pc room
    rw [h.anchors.stack, BitVec.add_assoc, ← BitVec.ofNat_add, limits.plus _ (by omega)]
    omega

theorem z_paired (ha : Signed base s a x y) (hb : Signed base t b x y)
    (za : ZAccess base s) (zb : ZAccess base t)
    (la : FrameLimits s) (lb : FrameLimits t) (same : ParsePublic s t) :
    ∃ ev, ev.length ≤ 200 ∧ Replay base a ev (zStored a) ∧ Replay base b ev (zStored b) ∧
      OutputReady base s (zStored a) x y ∧ OutputReady base t (zStored b) x y := by
  have left := za.advance ha.stable ha.anchors.stack
  have right := zb.advance hb.stable hb.anchors.stack
  have flow : PublicFlow [0#5, 2#5, 18#5] a b := by
    refine ⟨ha.pc.trans hb.pc.symm, ?_⟩
    intro r hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [ha.anchors.stack, hb.anchors.stack, same.flow.regs 2#5 (by decide)]
    · rw [ha.anchors.output, hb.anchors.output, same.flow.regs 18#5 (by decide)]
  obtain ⟨_, n, p, q, next⟩ := paired_one .finiteZ a b ha.pc hb.pc ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants flow left.one right.one
  have xa := left.one_exit ha.pc
  have xb := right.one_exit hb.pc
  have sa := ha.ready.advance p.stable
  have sb := hb.ready.advance q.stable
  obtain ⟨_, m, pa, pb, _⟩ := paired_zero .finiteZ (zOne a) (zOne b) xa.1 xb.1 sa.image sb.image
    sa.grants sb.grants next (left.advance p.stable xa.2.stack).zero (right.advance q.stable xb.2.stack).zero
  exact ⟨_, by rw [List.length_append]; exact Nat.add_le_add n m, p.append pa, q.append pb,
    ha.store left la (p.append pa), hb.store right lb (q.append pb)⟩

#print axioms FrameLimits.advance
#print axioms Signed.store
#print axioms z_paired

end Crypto.BlsG2Uncompress.RISCV64
