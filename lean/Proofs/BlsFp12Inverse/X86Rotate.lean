import Proofs.BlsFp12Inverse.X86Subtract
import Proofs.BlsFp6MulVStandard.X86Equal

namespace Crypto.BlsFp12Inverse.X86_64.Rotate

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2MulStandard.X86_64 (words_view)
open Crypto.BlsFp2MulNrStandard.X86_64 (wrapperRegion scalarRegion lane)
open Crypto.BlsFp6MulVStandard.X86_64 (input output outerLink Boundary AuthorityInputs
  modulusPool Call SegmentId Route Trace afterChild complete SamePublic)
open Crypto.BlsFp6Inverse.X86_64 (weaken_replay)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsFp12Conjugate (slice)

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] afterChild complete

private theorem upper {s : Cpu} (h : (readFp6 (byteView s.mem) (input s)).canonical) (hi : Bool) :
    (memoryWords s (lane (slice (fullRegion (input s)) 192 96) hi).base).value < BlsFpNeg.modulus := by
  rw [words_view]
  cases hi <;> simp only [lane, BlsFp2MulNrStandard.X86_64.offset, Crypto.HMACSHA256.regionSlice,
    slice, Bool.false_eq_true, if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact h.2.2.1
  · exact h.2.2.2

private def invoke {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a : Operand)
    {off : Nat} (entry : Entered c.cpu s ⟨d, .rotate a⟩ off) (ctx : Context c.cpu s)
    (member : (⟨d, .rotate a⟩,off) ∈ stages) (apart : a.apart d = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical) :
    Call hasADX (anchor c.cpu x86RotateDelta).rip := by
  have pc : s.rip = (anchor c.cpu x86RotateDelta).rip := entry.pc
  have src : input s = (layout c.cpu).address a.group a.index := entry.arg0 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := entry.arg1 (.target d) rfl
  have dest : fullRegion (output s) = (layout c.cpu).field d.group d.index := congrArg fullRegion dst
  have v := valid_layout c
  have inside := child_stack_inside c entry 192 (by decide)
  have belongs (p) (h : (BlsFp6MulVStandard.X86_64.stack s).Contains p) := child_inside c p (inside p h)
  have b : Boundary s := {
    live := entry.live
    inputValid := src.symm ▸ field_valid v a.group a.index
    outputValid := dst.symm ▸ field_valid v d.group d.index
    stackValid := child_stack_valid c entry 192 (by decide)
    linkValid := by
      unfold outerLink
      rw [link_slice entry]
      exact regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704 + 8 ≤ 2344)
    separate := by rw [dst, src]; exact fun p h => apart_fields v apart p ⟨h.2,h.1⟩
    stackInput := by rw [src]; exact fun p h => field_child v _ _ p ⟨inside p h.1,h.2⟩
    stackOutput := by rw [dst]; exact fun p h => field_child v _ _ p ⟨inside p h.1,h.2⟩
    stackLink := child_stack_link c entry 192 (by decide)
    outputLink := by rw [dst]; exact fun p h => field_child v _ _ p ⟨link_inside (c := c) entry p h.2,h.1⟩
    returnCanonical := child_return_canonical c entry member
    canonicalInput := src.symm ▸ ca
  }
  have code (id : SegmentId) : BlsFp6MulVStandard.X86_64.codeRegion hasADX s id =
      (Image.rotate id).region c.cpu := by
    unfold BlsFp6MulVStandard.X86_64.codeRegion
    rw [pc]
    cases id with
    | wrapper => rfl
    | child x => cases x <;> rfl
  have child : wrapperRegion (BlsFp6MulVStandard.X86_64.callee hasADX s.rip) =
      (Image.rotate (.child .wrapper)).region c.cpu := by
    rw [pc]
    cases ‹FeatureProfile› with | mk f => cases f <;> rfl
  have scalar (hi : Bool) : scalarRegion hasADX (BlsFp6MulVStandard.X86_64.callee hasADX s.rip) hi =
      (Image.rotate (.child (if hi then .add else .sub))).region c.cpu := by
    rw [pc]
    cases hi <;> rfl
  have table (hi) : modulusPool hasADX s hi = localPool c.cpu (.rotate hi) := by
    unfold modulusPool
    rw [pc]
    rfl
  have noCode (j : Image) (p) (h : (BlsFp6MulVStandard.X86_64.stack s).Contains p ∧ (j.region c.cpu).Contains p) :=
    c.separated p (.inr (belongs p h.1)) (.inl ⟨j,h.2⟩)
  let rights : AuthorityInputs hasADX s c.authority := {
    alive := entry.live
    inputExtent := b.inputValid
    stackExtent := b.stackValid
    stackNoWrap := by
      rw [entry.sp]
      have h := c.stackAvailable
      change 2344 ≤ (c.cpu.regs.get .rsp).toNat at h
      change 192 ≤ (c.cpu.regs.get .rsp - 632#64 - 8#64).toNat
      bv_omega
    alignSP := nested_stack_aligned c entry
    alignInput := by rw [src]; exact field_aligned c _ _
    linkCanonical := by
      rw [pc]
      exact ((c.codeRights (.rotate .wrapper)).code 36
        (by cases ‹FeatureProfile› with | mk f => cases f <;> decide +kernel)).1
    childExtent := by rw [child]; exact c.codeValid _
    scalarExtent := fun hi => by rw [scalar]; exact c.codeValid _
    poolExtent := fun hi => by rw [table]; exact c.localExtent _
    stackInput := b.stackInput
    stackChild := by rw [child]; exact noCode _
    stackScalar := fun hi => by rw [scalar]; exact noCode _
    stackPool := fun hi p h => c.separated p (.inr (belongs p h.1))
      (.inr (.inl (.inr (.inr ⟨.rotate hi,table hi ▸ h.2⟩))))
    childLoaded := by rw [pc]; exact ctx.mapped (.rotate (.child .wrapper))
    scalarLoaded := fun hi => by
      rw [pc]
      cases hi
      · exact ctx.mapped (.rotate (.child .sub))
      · exact ctx.mapped (.rotate (.child .add))
    readInput := by rw [src]; exact read_operand c a
    readPool := fun hi p h => c.readConstants p (.inr (.inr ⟨.rotate hi,table hi ▸ h⟩))
    execChild := by rw [child]; exact exec_image c _
    execScalar := fun hi => by rw [scalar]; exact exec_image c _
    readStack := fun p h => c.readStack p (belongs p h)
    writeStack := fun p h => c.writeStack p (belongs p h)
    modulusMatches := fun hi => by
      have value := c.localMatch (.rotate hi)
      rw [Crypto.BlsFp2Inverse.X86_64.limbs_view] at value
      rw [words_view,table]
      have width : (localPool c.cpu (.rotate hi)).bytes = 48 := by cases hi <;> rfl
      have insideTable (p) (h : (⟨(localPool c.cpu (.rotate hi)).base, 48⟩ : Region).Contains p) :
          (localPool c.cpu (.rotate hi)).Contains p := by
        unfold Region.Contains
        rw [width]
        exact h
      exact (Crypto.BlsFp12Conjugate.words_agree _ _ (by have ok := c.localExtent (.rotate hi); unfold Region.Valid at ok; rw [width] at ok; exact ok)
        (fun p h => ctx.constants p (.inr (.inr ⟨.rotate hi,insideTable p h⟩)))).trans value
    canonicalLeft := upper b.canonicalInput
  }
  exact {
    cpu := s
    authority := c.authority
    pc := pc
    boundary := b
    childInputs := rights
    loadedWrapper := by rw [pc]; exact ctx.mapped (.rotate .wrapper)
    extent := fun id => by rw [code]; exact c.codeValid _
    target := by
      rw [pc]
      have h := ((c.codeRights (.rotate (.child .wrapper))).code 0
        (by cases ‹FeatureProfile› with | mk f => cases f <;> decide +kernel)).1
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
      exact h
    stackCode := fun id => by rw [code]; exact noCode _
    outCode := fun id p h => c.separated p (output_exclusive c d p (dest ▸ h.1)) (.inl ⟨.rotate id,code id ▸ h.2⟩)
    outPool := fun hi p h => c.separated p (output_exclusive c d p (dest ▸ h.1))
      (.inr (.inl (.inr (.inr ⟨.rotate hi,table hi ▸ h.2⟩))))
    executable := fun id => by rw [code]; exact exec_image c _
    outWrite := by rw [dst]; exact write_destination c d
    link := fun p h => c.readStack p (child_inside c p (link_inside (c := c) entry p h))
  }

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a : Operand)
    {off : Nat} (entry : Entered c.cpu s ⟨d, .rotate a⟩ off) (ctx : Context c.cpu s)
    (member : (⟨d, .rotate a⟩,off) ∈ stages) (apart : a.apart d = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical) :
    ∃ t : BlsFp6MulVStandard.X86_64.Trace, Route (invoke c d a entry ctx member apart ca) t ∧
      ChildResult c s (complete (afterChild hasADX s)) ⟨d, .rotate a⟩ (t.events hasADX s) := by
  let i := invoke c d a entry ctx member apart ca
  obtain ⟨t, r⟩ := BlsFp6MulVStandard.X86_64.run i
  have src : input s = (layout c.cpu).address a.group a.index := entry.arg0 (.source a) rfl
  have dst : output s = (layout c.cpu).address d.group d.index := entry.arg1 (.target d) rfl
  have sub : BlsFp6Mul.X86_64.Subset (BlsFp6MulVStandard.X86_64.clipped i) c.authority :=
    ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have lifted := weaken_replay sub r.path
  have path : Path c.cpu c.authority s (t.events hasADX s) (complete (afterChild hasADX s)) := by
    simpa only [List.append_nil] using Path.rotate (child := s) entry.pc lifted (.nil _)
  refine ⟨t, r, path, ⟨?_,?_⟩, r.abi.pc, r.abi.stack, r.abi.live, r.abi.saved⟩
  · have v := BlsFp6MulVStandard.X86_64.serial_values i t r
    change (readFp6 (byteView (complete (afterChild hasADX s)).mem) (output s)).values =
      BlsFp6MulVStandard.ethlibReference (readFp6 (byteView s.mem) (input s)).bytes at v
    rw [dst,src] at v
    exact v
  · intro p away outside
    apply congrArg (fun x => some (none,x))
    apply r.path.keeps_unwritable
    intro w
    rcases w.2 with frame | out
    · exact away (child_stack_inside c entry 192 (by decide) p frame)
    · change (fullRegion (output s)).Contains p at out
      rw [dst] at out
      exact outside out

theorem together {x y : Val} (eq : x = y) {l : Call hasADX x} {r : Call hasADX y}
    {a b : BlsFp6MulVStandard.X86_64.Trace} (u : Route l a) (v : Route r b) (same : SamePublic l.cpu r.cpu) :
    a.events hasADX l.cpu = b.events hasADX r.cpu := by
  subst y
  exact BlsFp6MulVStandard.X86_64.public_trace u v same

end Crypto.BlsFp12Inverse.X86_64.Rotate
