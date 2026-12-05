import Proofs.BlsFp12MulLine.X86Binary
import Proofs.BlsFp6MulV.X86Trace

namespace Crypto.BlsFp12MulLine.X86_64.Rotate

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulV.X86_64
  (input output outerLink Boundary Route complete rotated_words prepared outside)

set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

theorem execution {base : Val} (c : Invocation base) {s : Cpu} (d a : Fp6Slot)
    (here : Located c.cpu s (.fp6 d (.rotate a))) (loaded : Placed c.cpu s c.authority)
    (ctx : Context c.cpu s) (can : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical) :
    ∃ trace : BlsFp6MulV.X86_64.Trace, Route s c.authority trace ∧
      Path c.cpu c.authority s (trace.events s) (complete s) ∧
      ChildResult c.cpu s (complete s) (.fp6 d (.rotate a)) ∧ Boundary s := by
  have pc : s.rip = (anchor c.cpu .rotate6).rip := here.pc
  have childRip (q : Cpu) : (BlsFp6MulV.X86_64.child q).rip = BlsFp6MulV.X86_64.callee q.rip := rfl
  have addr (img : BlsFp6MulV.X86_64.Image) : img.address s = (Image.rotation6 img).addr c.cpu := by
    cases img with
    | wrapper => exact pc
    | inner nested =>
      cases nested <;>
        simp only [BlsFp6MulV.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, childRip, pc, Image.addr]
  have placed : BlsFp6MulV.X86_64.Placed s s c.authority :=
    ⟨fun img => (addr img).symm ▸ loaded.image (.rotation6 img),
      fun img => (addr img).symm ▸ loaded.exec (.rotation6 img)⟩
  have src : input s = a.address (layout c.cpu) := here.first
  have dst : output s = d.address (layout c.cpu) := here.output
  have linkEq : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have stackEq : BlsFp6MulV.X86_64.stack s = slice (stack c.cpu) 40 272 :=
    short_stack_eq c here.stack 272 40 (by decide)
  have poolEq := rotate_pool pc
  have inChild (p : Val) (hit : (BlsFp6MulV.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 40 + 272 ≤ 320) (by decide) (stackEq ▸ hit)
  have inPool (p : Val) (hit : (BlsFp6MulV.X86_64.pool s).Contains p) : (pool c.cpu).Contains p :=
    short_pool_inside c p (poolEq ▸ hit)
  have bnd : Boundary s := by
    refine {
      live := here.live
      inputValid := src.symm ▸ a.valid (valid_layout c)
      outputValid := dst.symm ▸ d.valid (valid_layout c)
      stackValid := stackEq.symm ▸ slice_valid _ _ _ c.stackValid (by change 40+272 ≤ 1720; decide) (by decide)
      poolValid := poolEq.symm ▸ short_pool_valid c
      linkValid := linkEq.symm ▸ short_link_valid c
      shares := ?_
      stackInput := ?_
      stackOutput := ?_
      stackPool := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), inPool p h.2⟩
      stackLink := ?_
      outputLink := ?_
      outputPool := ?_
      canonicalInput := src.symm ▸ can
      modulus := ?_
      childTarget := ?_
      childReturn := ((placed.code .wrapper).code 36 (by decide +kernel)).1
      nestedTargets := ?_
      nestedReturns := ?_
      returnCanonical := here.returnCanonical
    }
    · rw [src, dst]
      exact Fp6Slot.alias (valid_layout c) d a
    · rw [src]
      exact fun p h => a.child_apart (valid_layout c) p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => d.child_apart (valid_layout c) p ⟨inChild p h.1, h.2⟩
    · rw [stackEq, linkEq]
      exact slices_disjoint _ 40 272 312 8 c.stackValid (by decide)
        (by change 312+8 ≤ 1720; decide) (by decide) (by decide)
    · rw [dst]
      exact fun p h => d.child_apart (valid_layout c) p ⟨child_link_inside c p (linkEq ▸ h.2), h.1⟩
    · rw [dst]
      intro p h
      exact (wide_held c d p h.1).elim
        (fun stk => c.stackPool p ⟨stk, inPool p h.2⟩)
        (fun buffer => c.statePool p ⟨buffer, inPool p h.2⟩)
    · rw [poolEq]
      change readWords (byteView s.mem) ((pool c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
    · have loaded := ((placed.code (.inner .wrapper)).code 0 (by decide +kernel)).1
      simpa only [BlsFp6MulV.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, childRip,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loaded
    · intro site
      cases site with
      | difference =>
        have loaded := ((placed.code (.inner .subtract)).code 0 (by decide +kernel)).1
        simpa only [BlsFp6MulV.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, childRip,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loaded
      | sum =>
        have loaded := ((placed.code (.inner .addition)).code 0 (by decide +kernel)).1
        simpa only [BlsFp6MulV.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, childRip,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using loaded
    · intro site
      have loaded := ((placed.code (.inner .wrapper)).code (site.offset+5) (by cases site <;> decide +kernel)).1
      simpa only [BlsFp6MulV.X86_64.Image.address, BlsFp2MulNr.X86_64.Image.address, childRip] using loaded
  have grants : BlsFp6MulV.X86_64.Grants s c.authority :=
    ⟨src.symm ▸ wide_read c a, dst.symm ▸ wide_write c d,
      fun p h => c.readStack p (child_inside c p (inChild p h)),
      fun p h => c.writeStack p (child_inside c p (inChild p h)),
      fun p h => c.readStack p (child_inside c p (child_link_inside c p (linkEq ▸ h))),
      fun p h => c.readPool p (inPool p h)⟩
  obtain ⟨trace, route⟩ := BlsFp6MulV.X86_64.run s bnd grants placed
  have path : Path c.cpu c.authority s (trace.events s) (complete s) := by
    simpa only [List.append_nil] using Path.rotation6 addr route.path (.nil _)
  have ready := prepared s bnd.live
  refine ⟨trace, route, path, ⟨⟨?_, ?_⟩, route.abi.pc, route.abi.stack, route.abi.live, route.abi.saved⟩, bnd⟩
  · refine ⟨(read6 (layout c.cpu) (byteView s.mem) a).mulByV, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (byteView (complete s).mem) (d.address (layout c.cpu))).values = _
      rw [← dst, route.abi.memory, rotated_words s bnd route.child ready route.rotation, src]
      change (BlsFp6MulV.rotate (readFp6 (byteView s.mem) (a.address (layout c.cpu)))).values =
        fromFp6 (toFp6 (readFp6 (byteView s.mem) (a.address (layout c.cpu))).bytes).mulByV
      exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p childAway outputAway
    have noStack : ¬(BlsFp6MulV.X86_64.stack s).Contains p := fun h => childAway (inChild p h)
    have noOutput : ¬(fullRegion (output s)).Contains p := by rw [dst]; exact outputAway
    rw [route.abi.memory]
    exact outside s bnd route.child ready route.rotation p noStack noOutput

end Crypto.BlsFp12MulLine.X86_64.Rotate
