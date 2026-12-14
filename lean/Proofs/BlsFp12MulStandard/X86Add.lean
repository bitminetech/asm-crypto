import Proofs.BlsFp12MulStandard.X86Multiply
import Proofs.BlsFp6AddStandard.X86Equal
import Proofs.BlsFp6AddStandard.X86Trace
import Proofs.BlsFp2MulStandard.X86Leaf
import Proofs.ARM64.ImportedDisclosure

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (disclosure_region_offset)

theorem exec_image {base : Val} (c : Invocation base) (i : Image) (p : Val)
    (hit : (i.region c.cpu).Contains p) : canonical p = true ∧ c.authority.executable p := by
  obtain ⟨j, eq⟩ := disclosure_region_offset _ _ hit
  rw [eq]
  exact (c.codeRights i).code j j.isLt

namespace Add

open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6AddStandard.X86_64 (Call Run left right dst coefficient SamePublic pool outerLink
  wrapperRegion childRegion scalarRegion clipped family)
open Crypto.BlsFp2AddStandard.X86_64 (returned)
open Crypto.BlsFp2MulStandard.X86_64 (words_view)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxHeartbeats 950000
set_option maxRecDepth 20000

private def targetBase (s : Cpu) := (anchor s (if hasADX then x86ShaAddDelta else x86AddDelta)).rip

private theorem canonical_lane {r : Region} {s : Cpu}
    (h : (readFp6 (byteView s.mem) r.base).canonical) (i : Fin 3) (hi : Bool) :
    (memoryWords s (coefficient r i hi).base).value < Crypto.BlsFpNeg.modulus := by
  rw [words_view]
  rcases h with ⟨⟨c0,c1⟩, ⟨c2,c3⟩, ⟨c4,c5⟩⟩
  fin_cases i <;> cases hi <;>
    simp only [coefficient, BlsFp6AddStandard.X86_64.lane, BlsFp2AddStandard.X86_64.lane,
      Crypto.HMACSHA256.regionSlice, BlsFp2AddStandard.X86_64.offset, Bool.false_eq_true,
      if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

private abbrev site (d : Destination) (a b : Operand) : Site := ⟨d, .add a b⟩

private def invoke {base : Val} (c : Invocation base) {s : Cpu} {d a b offset}
    (entry : Entered c.cpu s (site d a b) offset) (ctx : Context c.cpu s)
    (member : (site d a b, offset) ∈ stages) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical) :
    Call hasADX (targetBase c.cpu) := by
  let l := layout c.cpu
  have v := valid_layout c
  have L : left s = l.field a.group a.index := by
    unfold left
    rw [entry.arg0 (.source a) rfl]
    rfl
  have R : right s = l.field b.group b.index := by
    unfold right
    rw [entry.arg1 (.source b) rfl]
    rfl
  have W : dst s = l.field d.group d.index := by
    unfold dst
    rw [entry.arg2 (.target d) rfl]
    rfl
  have localFrame := child_stack_inside c entry 64 (by decide)
  have stackIn (p) (h : (BlsFp6AddStandard.X86_64.frame s).Contains p) := child_inside c p (localFrame p h)
  have leftApart : a.apart d = true := ((Bool.and_eq_true _ _).mp apart).1
  have rightApart : b.apart d = true := ((Bool.and_eq_true _ _).mp apart).2
  have wr : wrapperRegion (targetBase c.cpu) = (Image.add .wrapper).region c.cpu := by
    cases ‹FeatureProfile› with | mk f => cases f <;> rfl
  have ch : childRegion hasADX (targetBase c.cpu) = (Image.add (.child .wrapper)).region c.cpu := by
    cases ‹FeatureProfile› with | mk f => cases f <;> rfl
  have sc : scalarRegion hasADX (targetBase c.cpu) = (Image.add (.child .add)).region c.cpu := by
    cases ‹FeatureProfile› with | mk f => cases f <;> rfl
  have outCode (i) (p) (h : (dst s).Contains p ∧ (Image.region c.cpu i).Contains p) :=
    c.separated p (output_exclusive c d p (W ▸ h.1)) (.inl ⟨i,h.2⟩)
  have stackCode (i) (p) (h : (BlsFp6AddStandard.X86_64.frame s).Contains p ∧ (Image.region c.cpu i).Contains p) :=
    c.separated p (.inr (stackIn p h.1)) (.inl ⟨i,h.2⟩)
  have modulus : memoryWords s (localPool c.cpu .add).base = BlsFpNeg.modulusWords := by
    have value := c.localMatch .add
    rw [Crypto.BlsFp2Inverse.X86_64.limbs_view] at value
    rw [words_view]
    exact (Crypto.BlsFp12Conjugate.words_agree _ _ (c.localExtent .add)
      (fun p h => ctx.constants p (.inr ⟨.add,h⟩))).trans value
  refine {
    cpu := s
    authority := c.authority
    pc := entry.pc
    live := entry.live
    wrapperLoaded := ctx.mapped (.add .wrapper)
    childLoaded := ctx.mapped (.add (.child .wrapper))
    scalarLoaded := ctx.mapped (.add (.child .add))
    wrapperExtent := by rw [wr]; exact c.codeValid _
    childExtent := by rw [ch]; exact c.codeValid _
    scalarExtent := by rw [sc]; exact c.codeValid _
    poolExtent := c.localExtent .add
    stackExtent := child_stack_valid c entry 64 (by decide)
    stackNoWrap := by
      rw [entry.sp]
      have h := c.stackAvailable
      change 2920 ≤ (c.cpu.regs.get .rsp).toNat at h
      change 64 ≤ (c.cpu.regs.get .rsp - 1208#64 - 8#64).toNat
      bv_omega
    leftExtent := L.symm ▸ field_valid v _ _
    rightExtent := R.symm ▸ field_valid v _ _
    dstExtent := W.symm ▸ field_valid v _ _
    linkExtent := by
      unfold outerLink
      rw [link_slice entry]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704 + 8 ≤ 2920)
    alignedSP := nested_stack_aligned c entry
    alignedLeft := by rw [L]; exact field_aligned c _ _
    alignedRight := by rw [R]; exact field_aligned c _ _
    alignedOut := by rw [W]; exact field_aligned c _ _
    canonicalReturn := child_return_canonical c entry member
    outputLeft := by rw [W,L]; exact fun p h => apart_fields v leftApart p ⟨h.2,h.1⟩
    outputRight := by rw [W,R]; exact fun p h => apart_fields v rightApart p ⟨h.2,h.1⟩
    outputWrapper := by rw [wr]; exact outCode _
    outputChild := by rw [ch]; exact outCode _
    outputScalar := by rw [sc]; exact outCode _
    outputPool := fun p h => c.separated p (output_exclusive c d p (W ▸ h.1))
      (.inr (.inl (.inr ⟨.add,h.2⟩)))
    outputLink := fun p h => field_child v _ _ p ⟨link_inside (c := c) entry p h.2,W ▸ h.1⟩
    stackLeft := fun p h => field_child v _ _ p ⟨localFrame p h.1,L ▸ h.2⟩
    stackRight := fun p h => field_child v _ _ p ⟨localFrame p h.1,R ▸ h.2⟩
    stackDst := fun p h => field_child v _ _ p ⟨localFrame p h.1,W ▸ h.2⟩
    stackWrapper := by rw [wr]; exact stackCode _
    stackChild := by rw [ch]; exact stackCode _
    stackScalar := by rw [sc]; exact stackCode _
    stackPool := fun p h => c.separated p (.inr (stackIn p h.1)) (.inr (.inl (.inr ⟨.add,h.2⟩)))
    stackLink := child_stack_link c entry 64 (by decide)
    execWrapper := by rw [wr]; exact exec_image c _
    execChild := by rw [ch]; exact exec_image c _
    execScalar := by rw [sc]; exact exec_image c _
    readLeft := fun p h => read_operand c a p (L ▸ h)
    readRight := fun p h => read_operand c b p (R ▸ h)
    readPool := fun p h => c.readConstants p (.inr ⟨.add,h⟩)
    readFrame := fun p h => c.readStack p (stackIn p h)
    readLink := fun p h => c.readStack p (child_inside c p (link_inside (c := c) entry p h))
    writeFrame := fun p h => c.writeStack p (stackIn p h)
    readOut := fun p h => (output_exclusive c d p (W ▸ h)).elim (c.readOutput p) (c.readStack p)
    writeOut := fun p h => write_destination c d p (W ▸ h)
    modulusMatches := modulus
    canonicalLeft := by rw [L]; exact canonical_lane ca
    canonicalRight := by rw [R]; exact canonical_lane cb }

private def decode (m : Arm64.Memory) (r : Region) : BlsFp6Add.Coefficients :=
  let x := readFp6 m r.base
  ⟨x.c0, x.c1, x.c2⟩

private theorem decode_eq (s : Cpu) (r : Region) :
    decode (byteView s.mem) r = BlsFp6AddStandard.X86_64.coefficients s r := by
  simp only [words_view, decode, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.readFp2, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.coefficientOffset, BlsFp6AddStandard.X86_64.coefficients, coefficient,
    BlsFp6AddStandard.X86_64.lane, BlsFp2AddStandard.X86_64.lane,
    Crypto.HMACSHA256.regionSlice, BlsFp2AddStandard.X86_64.offset, Bool.false_eq_true,
    if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl


private theorem resultOf {base : Val} (c : Invocation base) {s t : Cpu} {events} {d a b offset}
    (entry : Entered c.cpu s (site d a b) offset) (ctx : Context c.cpu s)
    (member : (site d a b, offset) ∈ stages) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical)
    (linked : LinkedReplay (family hasADX (targetBase c.cpu)) c.authority s events t)
    (same : ∀ p, ¬ (BlsFp6AddStandard.X86_64.scope hasADX (targetBase c.cpu) s).exclusive p →
      t.mem.read p = s.mem.read p)
    (res : BlsFp6AddStandard.X86_64.VerifiedResult (invoke c entry ctx member apart ca cb) t) :
    ChildResult c s t (site d a b) events := by
  have walk : Path c.cpu c.authority s events t := by
    simpa only [List.append_nil] using Path.add (child := anchor c.cpu (if hasADX then x86ShaAddDelta else x86AddDelta)) (start := c.cpu) rfl linked (.nil _)
  refine ⟨walk, ⟨?_, ?_⟩, res.returns, res.stack, res.live, res.saved⟩
  · let u := decode (byteView s.mem) ((layout c.cpu).field a.group a.index)
    let v := decode (byteView s.mem) ((layout c.cpu).field b.group b.index)
    have h := res.value
    change (BlsFp6AddStandard.X86_64.coefficients t (dst s)).values =
      BlsFp6AddStandard.ethlibReference (BlsFp6AddStandard.X86_64.coefficients s (left s)).bytes
        (BlsFp6AddStandard.X86_64.coefficients s (right s)).bytes at h
    rw [← decode_eq,← decode_eq,← decode_eq] at h
    unfold left right dst at h
    rw [entry.arg0 (.source a) rfl,entry.arg1 (.source b) rfl,entry.arg2 (.target d) rfl] at h
    exact h.trans ((BlsFp6AddStandard.ethlib_agreement u v ca cb).trans (BlsFp12Mul.value_add _ _ ca cb).symm)
  · intro p away outside
    apply congrArg (fun x => some (none,x))
    apply same p
    rintro (nested | hit)
    · exact away (child_stack_inside c entry 64 (by decide) p nested)
    · change (dst s).Contains p at hit
      unfold dst at hit
      rw [entry.arg2 (.target d) rfl] at hit
      exact outside hit

private theorem unchanged_cpu (t : Cpu) : ({t with mem := t.mem} : Cpu) = t := by cases t; rfl

attribute [local irreducible] returned

private theorem serial_result {base : Val} {c : Call hasADX base}
    (r : Run c)
    (path : LinkedReplay (family hasADX base) (clipped c) c.cpu r.trace (returned r.high.out)) :
    LinkedReplay (family hasADX base) c.authority c.cpu r.trace (returned r.high.out) ∧
    (∀ p, ¬ (BlsFp6AddStandard.X86_64.scope hasADX base c.cpu).exclusive p →
      (returned r.high.out).mem.read p = c.cpu.mem.read p) ∧
    BlsFp6AddStandard.X86_64.VerifiedResult c (returned r.high.out) := by
  have res := r.verified_result path (returned r.high.out).mem (fun _ _ => rfl)
  have same := unchanged_cpu (returned r.high.out)
  exact ⟨(r.serial path).1, (r.serial path).2,
    Eq.mp (congrArg (BlsFp6AddStandard.X86_64.VerifiedResult c) same) res⟩

private theorem result {base : Val} (c : Invocation base) {s : Cpu} {d a b offset}
    (entry : Entered c.cpu s (site d a b) offset) (ctx : Context c.cpu s)
    (member : (site d a b, offset) ∈ stages) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical)
    (r : Run (invoke c entry ctx member apart ca cb))
    (path : LinkedReplay (family hasADX (targetBase c.cpu)) (clipped (invoke c entry ctx member apart ca cb))
      s r.trace (returned r.high.out)) :
    ChildResult c s (returned r.high.out) (site d a b) r.trace := by
  have done := serial_result r path
  exact resultOf c entry ctx member apart ca cb done.1 done.2.1 done.2.2

private theorem together {x y : Val} (eq : x = y) {l : Call hasADX x} {r : Call hasADX y}
    (a : Run l) (b : Run r) (same : SamePublic l.cpu r.cpu) : a.trace = b.trace := by
  subst y
  exact BlsFp6AddStandard.X86_64.paired a b same

theorem pair {base : Val} (c d : Invocation base) (target : Destination) (a b : Operand)
    {s t : Cpu} {offset} (member : (site target a b, offset) ∈ stages) (apart : (site target a b).disjoint = true)
    (l : Entered c.cpu s (site target a b) offset) (r : Entered d.cpu t (site target a b) offset)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t)
    (la : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) (byteView t.mem) a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) (byteView t.mem) b.group b.index).canonical)
    (pc : c.cpu.rip = d.cpu.rip) (same : SamePublic s t) :
    ∃ outL outR events, events.length ≤ BlsFp6AddStandard.X86_64.stepCount ∧
      ChildResult c s outL (site target a b) events ∧ ChildResult d t outR (site target a b) events := by
  obtain ⟨x, px⟩ := BlsFp6AddStandard.X86_64.run (invoke c l ctxL member apart la lb)
  obtain ⟨y, py⟩ := BlsFp6AddStandard.X86_64.run (invoke d r ctxR member apart ra rb)
  have eq : targetBase c.cpu = targetBase d.cpu := congrArg
    (fun q => q + BitVec.ofInt 64 (if hasADX then x86ShaAddDelta else x86AddDelta)) pc
  have observed := together eq x y same
  exact ⟨_, _, x.trace, x.count.le, result c l ctxL member apart la lb x px,
    observed.symm ▸ result d r ctxR member apart ra rb y py⟩

end Add
end Crypto.BlsFp12MulStandard.X86_64
