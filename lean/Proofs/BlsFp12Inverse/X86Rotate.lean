import Proofs.BlsFp12Inverse.X86ChildSupport
import Proofs.BlsFp12Inverse.Values
import Proofs.BlsFp6MulV.X86Trace

namespace Crypto.BlsFp12Inverse.X86_64.Rotate

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulV.X86_64
  (input output outerLink Boundary Route complete rotated_words prepared outside)

set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

private theorem rotate_pool {outer s : Cpu} (pc : s.rip = (anchor outer x86RotateDelta).rip) :
    BlsFp6MulV.X86_64.pool s = shortPool outer := by
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6MulV.x86CalleeDelta +
    BitVec.ofInt 64 (BlsFp2MulNr.x86SubDelta + BlsFpSub.x86ModulusOffset), 48⟩ : Region) =
    ⟨outer.rip + BitVec.ofInt 64 x86MulDelta + BitVec.ofInt 64 BlsFp6Mul.x86MulDelta + 58848#64, 48⟩
  rw [pc]
  simp only [anchor, BitVec.add_assoc]
  rfl

theorem execution {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} (d : Destination) (a : Operand)
    (here : Entered c.cpu s ⟨d, .rotate a⟩ off) (member : (⟨d, .rotate a⟩, off) ∈ stages)
    (ctx : Context c.cpu s) (can : (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index)).canonical) :
    ∃ trace : BlsFp6MulV.X86_64.Trace, Route s c.authority trace ∧
      Path c.cpu c.authority s (trace.events s) (complete s) ∧
      ChildResult c s (complete s) ⟨d, .rotate a⟩ (trace.events s) ∧ Boundary s := by
  have pc : s.rip = (anchor c.cpu x86RotateDelta).rip := here.pc
  have childRip (q : Cpu) : (BlsFp6MulV.X86_64.child q).rip = BlsFp6MulV.X86_64.callee q.rip := rfl
  have addr := rotate_address pc
  have placed : BlsFp6MulV.X86_64.Placed s s c.authority :=
    ⟨fun img => (addr img).symm ▸ ctx.mapped (.rotate img),
      fun img => (addr img).symm ▸ c.codeRights (.rotate img)⟩
  have src : input s = (layout c.cpu).address a.group a.index := here.arg1 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := here.arg0 (.target d) rfl
  have linkEq := link_slice here
  have poolEq := rotate_pool pc
  have inChild (p : Val) (hit : (BlsFp6MulV.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_stack_inside c here 272 (by decide) p hit
  have inPool (p : Val) (hit : (BlsFp6MulV.X86_64.pool s).Contains p) : (mulPool c.cpu).Contains p :=
    short_pool_inside c.cpu p (poolEq ▸ hit)
  have bnd : Boundary s := by
    refine {
      live := here.live
      inputValid := src.symm ▸ field_valid (valid_layout c) a.group a.index
      outputValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
      stackValid := child_stack_valid c here 272 (by decide)
      poolValid := poolEq.symm ▸ short_pool_valid c
      linkValid := by
        change (⟨s.regs.get .rsp, 8⟩ : Region).Valid
        rw [linkEq]
        exact regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704+8 ≤ 2344)
      shares := ?_
      stackInput := ?_
      stackOutput := ?_
      stackPool := fun p h => c.separated p (.inr (child_inside c p (inChild p h.1))) (.inr (.inl (.inr (inPool p h.2))))
      stackLink := ?_
      outputLink := ?_
      outputPool := ?_
      canonicalInput := src.symm ▸ can
      modulus := ?_
      childTarget := ?_
      childReturn := ((placed.code .wrapper).code 36 (by decide +kernel)).1
      nestedTargets := ?_
      nestedReturns := ?_
      returnCanonical := child_return_canonical c here member
    }
    · rw [src, dst]
      exact operand_alias _ (valid_layout c) d a
    · rw [src]
      exact fun p h => field_child (valid_layout c) a.group a.index p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => field_child (valid_layout c) d.group d.index p ⟨inChild p h.1, h.2⟩
    · exact child_stack_link c here 272 (by decide)
    · rw [dst]
      exact fun p h => field_child (valid_layout c) d.group d.index p
        ⟨link_inside (c := c) here p h.2, h.1⟩
    · rw [dst]
      exact fun p h => c.separated p (output_exclusive c d p h.1) (.inr (.inl (.inr (inPool p h.2))))
    · rw [poolEq]
      exact short_pool_matches c ctx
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
    ⟨src.symm ▸ read_operand c a, dst.symm ▸ write_destination c d,
      fun p h => c.readStack p (child_inside c p (inChild p h)),
      fun p h => c.writeStack p (child_inside c p (inChild p h)),
      fun p h => c.readStack p (child_inside c p (link_inside (c := c) here p h)),
      fun p h => c.readConstants p (.inr (inPool p h))⟩
  obtain ⟨trace, route⟩ := BlsFp6MulV.X86_64.run s bnd grants placed
  have path : Path c.cpu c.authority s (trace.events s) (complete s) := by
    simpa only [List.append_nil] using Path.rotate pc route.path (.nil _)
  have ready := BlsFp6MulV.X86_64.prepared s bnd.live
  refine ⟨trace, route, path, ⟨path, ⟨?_, ?_⟩, route.abi.pc, route.abi.stack, route.abi.live, route.abi.saved⟩, bnd⟩
  · change (readFp6 (byteView (complete s).mem) ((layout c.cpu).address d.group d.index)).values = _
    rw [← dst, route.abi.memory, rotated_words s bnd route.child ready route.rotation, src]
    change (BlsFp6MulV.rotate (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index))).values =
      fromFp6 (toFp6 (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index)).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p childAway outputAway
    have noStack : ¬(BlsFp6MulV.X86_64.stack s).Contains p := fun h => childAway (inChild p h)
    have noOutput : ¬(fullRegion (output s)).Contains p := by rw [dst]; exact outputAway
    rw [route.abi.memory]
    exact outside s bnd route.child ready route.rotation p noStack noOutput

end Crypto.BlsFp12Inverse.X86_64.Rotate
