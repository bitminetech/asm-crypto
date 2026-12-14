import Proofs.BlsFp12MulStandard.ARMBinary
import Proofs.BlsFp6SubStandard.ARMScheduledResult
import Proofs.BlsFp6SubStandard.ARMTrace

namespace Crypto.BlsFp12MulStandard.ARM64.Sub

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6SubStandard.ARM64 (Call Run left right dst coefficient)
open Crypto.BlsFp2SubStandard.ARM64 (returned)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private theorem canonical_lane {r : Region} {m : Arm64.Memory}
    (h : (readFp6 m r.base).canonical) (i : Fin 3) (hi : Bool) :
    (readWords m (coefficient r i hi).base).value < Crypto.BlsFpNeg.modulus := by
  rcases h with ⟨⟨c0,c1⟩, ⟨c2,c3⟩, ⟨c4,c5⟩⟩
  fin_cases i <;> cases hi <;>
    simp only [coefficient, BlsFp6SubStandard.ARM64.lane, BlsFp2SubStandard.ARM64.lane,
      Crypto.HMACSHA256.regionSlice, BlsFp2SubStandard.ARM64.offset, Bool.false_eq_true,
      if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

private abbrev site (d : Destination) (a b : Operand) : Site := ⟨d, .subtract a b⟩

private def invoke {base : Address} (c : Invocation base) {s : State} {d a b offset}
    (entry : Entered base c.cpu s (site d a b) offset) (ctx : Context base c.cpu s)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    Call (subBase base) := by
  let l := layout c.cpu
  have v := valid_layout c
  have L : left s = l.field a.group a.index := by
    unfold left
    rw [entry.argument0 (.source a) rfl]
    rfl
  have R : right s = l.field b.group b.index := by
    unfold right
    rw [entry.argument1 (.source b) rfl]
    rfl
  have W : dst s = l.field d.group d.index := by
    unfold dst
    rw [entry.argument2 (.target d) rfl]
    rfl
  have localFrame := child_frame_inside c entry.pointers 96 (by decide) (by decide)
  have belongs (p : Address) (h : (childFrame s 96).Contains p) : (frame c.cpu).Contains p :=
    child_inside c p (localFrame p h)
  have outCode (i : Image) : (dst s).Disjoint (codeArea base i) := fun p h =>
    c.noCodeWrite p (writable c d p (W ▸ h.1)) ⟨i,h.2⟩
  have stackCode (i : Image) : (childFrame s 96).Disjoint (codeArea base i) := fun p h =>
    c.noCodeWrite p (.inr (belongs p h.1)) ⟨i,h.2⟩
  have stackField (g : Group) (i : Fin 2) : (childFrame s 96).Disjoint (l.field g i) :=
    fun p h => v.childApart g p ⟨localFrame p h.1, field_inside v g i p h.2⟩
  have apart' : a.apart d = true ∧ b.apart d = true := Bool.and_eq_true _ _ |>.mp apart
  have aligned := aligned_child c arm64SubDelta (by decide +kernel)
  refine {
    cpu := s
    pc := entry.pc
    live := entry.live
    wrapperLoaded := ctx.loaded (.subtract .wrapper)
    childLoaded := ctx.loaded (.subtract (.child .wrapper))
    scalarLoaded := ctx.loaded (.subtract (.child .scalar))
    alignedCode := by change (childBase base arm64SubDelta).toNat % 4 = 0; omega
    alignedReturn := entry.linkAligned
    alignedSP := work_aligned c entry.pointers
    alignedLeft := by rw [L]; exact address_aligned c (.source a)
    alignedRight := by rw [R]; exact address_aligned c (.source b)
    alignedOut := by rw [W]; exact address_aligned c (.target d)
    alignedPool := c.alignedPool .subtract
    wrapperExtent := c.validCode (.subtract .wrapper)
    childExtent := c.validCode (.subtract (.child .wrapper))
    scalarExtent := c.validCode (.subtract (.child .scalar))
    leftExtent := L.symm ▸ field_valid v a.group a.index
    rightExtent := R.symm ▸ field_valid v b.group b.index
    dstExtent := W.symm ▸ field_valid v d.group d.index
    poolExtent := c.validPool .subtract
    stackExtent := child_frame_valid c entry.pointers 96 (by decide) (by decide)
    stackNoWrap := ?_
    outputLeft := by rw [L,W]; exact fun p h => apart_fields v apart'.1 p ⟨h.2,h.1⟩
    outputRight := by rw [R,W]; exact fun p h => apart_fields v apart'.2 p ⟨h.2,h.1⟩
    outputWrapper := outCode (.subtract .wrapper)
    outputChild := outCode (.subtract (.child .wrapper))
    outputScalar := outCode (.subtract (.child .scalar))
    outputPool := by rw [W]; exact pool_separate c d .subtract
    stackLeft := by rw [L]; exact stackField _ _
    stackRight := by rw [R]; exact stackField _ _
    stackDst := by rw [W]; exact stackField _ _
    stackWrapper := stackCode (.subtract .wrapper)
    stackChild := stackCode (.subtract (.child .wrapper))
    stackScalar := stackCode (.subtract (.child .scalar))
    stackPool := fun p h => c.noConstantWrite p (.inr (belongs p h.1)) (.inr ⟨.subtract,h.2⟩)
    readLeft := fun p h => read_operand c ctx a p (L ▸ h)
    readRight := fun p h => read_operand c ctx b p (R ▸ h)
    readPool := fun p h => ctx.read p (c.readConstants p (.inr ⟨.subtract,h⟩))
    readFrame := fun p h => ctx.read p (c.readStack p (belongs p h))
    writeOut := fun p h => write_destination c ctx d p (W ▸ h)
    writeFrame := fun p h => ctx.write p (c.writeStack p (belongs p h))
    modulusMatches := ctx.modulus c .subtract
    canonicalLeft := by rw [L]; exact canonical_lane ca
    canonicalRight := by rw [R]; exact canonical_lane cb }
  rw [entry.pointers.work]
  have total := c.stackAvailable
  have endpoint := frame_base_end c.cpu.sp 1248 (by unfold stackBytes at total; omega)
  change 96 ≤ (c.cpu.sp - 1248#64).toNat
  unfold stackBytes at total
  omega

private def decode (m : Arm64.Memory) (r : Region) : BlsFp6Sub.Coefficients :=
  let x := readFp6 m r.base
  ⟨x.c0, x.c1, x.c2⟩

private theorem decode_eq (m : Arm64.Memory) (r : Region) :
    decode m r = BlsFp6SubStandard.ARM64.coefficients m r := by
  simp only [decode, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.readFp2, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.coefficientOffset, BlsFp6SubStandard.ARM64.coefficients, coefficient,
    BlsFp6SubStandard.ARM64.lane, BlsFp2SubStandard.ARM64.lane,
    Crypto.HMACSHA256.regionSlice, BlsFp2SubStandard.ARM64.offset, Bool.false_eq_true,
    if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem computed {base : Address} {c : Call base} (r : Run c) :
    decode (returned r.high.out).mem (dst c.cpu) =
      BlsFp6Sub.subtractCoefficients (decode c.cpu.mem (left c.cpu)) (decode c.cpu.mem (right c.cpu)) := by
  rw [decode_eq, decode_eq, decode_eq]
  unfold BlsFp6SubStandard.ARM64.coefficients BlsFp6Sub.subtractCoefficients BlsFp2Sub.subtractCoefficients
  have output (i : Fin 3) (hi : Bool) :
      readWords (returned r.high.out).mem (coefficient (dst c.cpu) i hi).base =
        BlsFp6SubStandard.ARM64.value c.cpu i hi := r.words i hi
  rw [output 0 false, output 0 true, output 1 false, output 1 true, output 2 false, output 2 true]
  rfl

private theorem result {base : Address} (c : Invocation base) {s : State} {d a b offset}
    (entry : Entered base c.cpu s (site d a b) offset) (ctx : Context base c.cpu s)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (r : Run (invoke c entry ctx apart ca cb))
    (path : BlsFp6SubStandard.ARM64.Path (subBase base) s r.trace (returned r.high.out)) :
    ChildResult base c.cpu s (returned r.high.out) (site d a b) r.trace := by
  have cpu : (invoke c entry ctx apart ca cb).cpu = s := rfl
  refine ⟨embed_subtract path, ⟨?_, ?_⟩, r.state.2.1, r.state.1, r.state.2.2.1, registers r.abi⟩
  · let u := decode s.mem ((layout c.cpu).field a.group a.index)
    let v := decode s.mem ((layout c.cpu).field b.group b.index)
    have h := computed r
    change decode (returned r.high.out).mem (dst s) =
      BlsFp6Sub.subtractCoefficients (decode s.mem (left s)) (decode s.mem (right s)) at h
    unfold left right dst at h
    rw [entry.argument0 (.source a) rfl, entry.argument1 (.source b) rfl, entry.argument2 (.target d) rfl] at h
    change _ = BlsFp6Mul.fromFp6 (BlsFp6Mul.toFp6
      (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes - BlsFp6Mul.toFp6
      (readFp6 s.mem ((layout c.cpu).address b.group b.index)).bytes)
    exact (congrArg BlsFp6Sub.Coefficients.values h).trans
      ((BlsFp6Sub.coefficients_reference u v ca cb).trans (BlsFp12Mul.value_sub _ _ ca cb).symm)
  · intro p stack slot
    apply r.outside_frame
    change ¬(BlsFp6SubStandard.ARM64.scope (subBase base) s).exclusive p
    rintro (nested | hit)
    · exact stack (child_frame_inside c entry.pointers 96 (by decide) (by decide) p nested)
    · unfold dst at hit
      rw [entry.argument2 (.target d) rfl] at hit
      exact slot hit

theorem pair {base : Address} (c d : Invocation base) (target : Destination) (a b : Operand)
    {s t : State} {offset} (apart : (site target a b).disjoint = true)
    (l : Entered base c.cpu s (site target a b) offset) (r : Entered base d.cpu t (site target a b) offset)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (la : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) t.mem a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) t.mem b.group b.index).canonical)
    (same : PublicRegisters BlsFp2SubStandard.ARM64.publicEntry s t) :
    ∃ outL outR events, events.length ≤ BlsFp6SubStandard.ARM64.stepCount ∧
      ChildResult base c.cpu s outL (site target a b) events ∧
      ChildResult base d.cpu t outR (site target a b) events := by
  obtain ⟨x, px⟩ := BlsFp6SubStandard.ARM64.run (invoke c l ctxL apart la lb)
  obtain ⟨y, py⟩ := BlsFp6SubStandard.ARM64.run (invoke d r ctxR apart ra rb)
  have eq := BlsFp6SubStandard.ARM64.paired_trace x y same
  exact ⟨_, _, x.trace, x.count.le, result c l ctxL apart la lb x px,
    eq.symm ▸ result d r ctxR apart ra rb y py⟩

end Crypto.BlsFp12MulStandard.ARM64.Sub
