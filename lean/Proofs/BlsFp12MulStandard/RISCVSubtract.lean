import Proofs.BlsFp12MulStandard.RISCVMultiply
import Proofs.BlsFp6SubStandard.RISCVAmbient
import Proofs.BlsFp6SubStandard.RISCVTrace

namespace Crypto.BlsFp12MulStandard.RISCV64.Sub

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6SubStandard.RISCV64 (left right destination stack constants codeRegion
  coefficient Resources Run finish trace SamePublic)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (frame_base_end)

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem canonical_lane {r : Region} {m : Arm64.Memory}
    (h : (readFp6 m r.base).canonical) (i : Fin 3) (hi : Bool) :
    (readLimbs m (coefficient r i hi).base).value < Crypto.BlsFpNeg.modulus := by
  rcases h with ⟨⟨c0,c1⟩, ⟨c2,c3⟩, ⟨c4,c5⟩⟩
  fin_cases i <;> cases hi <;>
    simp only [coefficient, BlsFp6SubStandard.RISCV64.lane, BlsFp2SubStandard.RISCV64.lane,
      Crypto.HMACSHA256.regionSlice, BlsFp2SubStandard.RISCV64.offset, Bool.false_eq_true,
      if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5

private abbrev site (d : Destination) (a b : Operand) : Site := ⟨d, .subtract a b⟩

private def invoke {base : Addr} (c : Invocation base) {s : CPU} {d a b offset}
    (entry : Entered c.cpu s (site d a b) offset) (ctx : Context c s)
    (even : offset % 2 = 0) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    Resources (anchor c.cpu riscvSubDelta).pc := by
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
  have W : destination s = l.field d.group d.index := by
    unfold destination
    rw [entry.argument2 (.target d) rfl]
    rfl
  have pc : s.pc = (anchor c.cpu riscvSubDelta).pc := entry.pc
  have table : BlsFp6SubStandard.RISCV64.constants s = localPool c.cpu .subtract := by
    unfold BlsFp6SubStandard.RISCV64.constants
    rw [pc]
    rfl
  have place := subtract_image (s := s) (origin := c.cpu) pc
  have here (p) (h : (stack s).Contains p) := nested_stack_inside c entry 64 (by decide) p h
  have inside (p) (h : (stack s).Contains p) := child_inside c p (here p h)
  have code (i) : codeRegion s i = (Image.subtract i).region c.cpu := by
    unfold codeRegion
    rw [place]
    rfl
  have readAt (op : Operand) (p) (h : (l.field op.group op.index).Contains p) : s.mem.canRead p 1 = true := by
    apply ctx.canRead
    have w := field_inside v op.group op.index p h
    cases op with
    | other => exact c.readOther p w
    | input => exact c.readInput p w
    | scratch => exact c.readStack p (work_inside c p w)
    | sums => exact c.readStack p (sums_inside c p w)
    | result => exact c.readOutput p w
  have avail := c.stackAvailable
  have endpoint := frame_base_end (c.cpu.reg 2) 1264 (by unfold stackBytes at avail; omega)
  have tableSame : BlsFpPow.RISCV64.Standard.ReadSame s.mem c.cpu.mem (localPool c.cpu .subtract) :=
    fun p h => ctx.constant p (.inr ⟨.subtract,h⟩)
  have leftApart : a.apart d = true := ((Bool.and_eq_true _ _).mp apart).1
  have rightApart : b.apart d = true := ((Bool.and_eq_true _ _).mp apart).2
  refine {
    cpu := s
    pc := pc
    placed := ⟨fun i => place i ▸ ctx.mapped.code (.subtract i),
      fun i => place i ▸ ctx.mapped.exec (.subtract i), fun i => place i ▸ ctx.mapped.aligned (.subtract i)⟩
    codeExtent := fun i => by rw [code]; exact (c.placement (.subtract i)).window.noWrap
    alignedSP := by
      rw [entry.pointers.work]
      have aligned := c.stackAligned
      change (c.cpu.reg 2 - 1264#64).toNat % 16 = 0
      omega
    stackNoWrap := by
      rw [entry.pointers.work]
      change 64 ≤ (c.cpu.reg 2 - 1264#64).toNat
      unfold stackBytes at avail
      omega
    linkAligned := by
      rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod]
      have align : c.cpu.pc.toNat % 2 = 0 := c.mapped.aligned .wrapper
      rw [align, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      omega
    alignedLeft := by rw [L]; exact address_aligned c _ _
    alignedRight := by rw [R]; exact address_aligned c _ _
    alignedOut := by rw [W]; exact address_aligned c _ _
    alignedTable := by rw [table]; exact (c.localWindow .subtract).aligned
    leftReadable := by rw [L]; exact ⟨field_valid v _ _,readAt a⟩
    rightReadable := by rw [R]; exact ⟨field_valid v _ _,readAt b⟩
    tableReadable := by
      rw [table]
      exact ⟨(c.localWindow .subtract).extent,fun p h => ctx.canRead p
        (c.readConstants p (.inr ⟨.subtract,h⟩))⟩
    stackReadable := ⟨nested_stack_valid c entry 64 (by decide),
      fun p h => ctx.canRead p (c.readStack p (inside p h))⟩
    outExtent := W.symm ▸ field_valid v _ _
    writeStack := fun p h => ctx.canWrite p (c.writeStack p (inside p h))
    writeOut := fun p h => ctx.canWrite p ((output_exclusive c d p (W ▸ h)).elim (c.writeOutput p) (c.writeStack p))
    outSepLeft := by rw [W, L]; exact fun p h => apart_fields v leftApart p ⟨h.2,h.1⟩
    outSepRight := by rw [W, R]; exact fun p h => apart_fields v rightApart p ⟨h.2,h.1⟩
    outSepCode := fun i p h => c.separated p (output_exclusive c d p (W ▸ h.1))
      (.inl ⟨.subtract i, code i ▸ h.2⟩)
    outSepTable := fun p h => c.separated p (output_exclusive c d p (W ▸ h.1))
      (.inr (.inl (.inr ⟨.subtract, table ▸ h.2⟩)))
    stackSepLeft := fun p h => field_child v _ _ p ⟨here p h.1, L ▸ h.2⟩
    stackSepRight := fun p h => field_child v _ _ p ⟨here p h.1, R ▸ h.2⟩
    stackSepCode := fun i p h => c.separated p (.inr (inside p h.1)) (.inl ⟨.subtract i,code i ▸ h.2⟩)
    stackSepTable := fun p h => c.separated p (.inr (inside p h.1))
      (.inr (.inl (.inr ⟨.subtract, table ▸ h.2⟩)))
    stackSepOut := fun p h => field_child v _ _ p ⟨here p h.1, W ▸ h.2⟩
    poolMatches := by
      rw [table]
      exact (tableSame.limbs (c.localWindow .subtract).extent (by decide : 48 ≤ 48)).trans (c.localMatch .subtract)
    leftCanonical := by rw [L]; exact canonical_lane ca
    rightCanonical := by rw [R]; exact canonical_lane cb }

private def decode (m : Arm64.Memory) (r : Region) : BlsFp6Sub.Coefficients :=
  let x := readFp6 m r.base
  ⟨x.c0, x.c1, x.c2⟩

private theorem decode_eq (s : CPU) (r : Region) :
    decode s.mem r = BlsFp6SubStandard.RISCV64.coefficients s r := by
  simp only [decode, readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.readFp2, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.coefficientOffset, BlsFp6SubStandard.RISCV64.coefficients, coefficient,
    BlsFp6SubStandard.RISCV64.lane, BlsFp2SubStandard.RISCV64.lane,
    Crypto.HMACSHA256.regionSlice, BlsFp2SubStandard.RISCV64.offset, Bool.false_eq_true,
    if_false, if_true, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

private theorem computed {base : Addr} (c : Resources base) (r : Run c.cpu) :
    decode (finish c.cpu).mem (destination c.cpu) =
      BlsFp6Sub.subtractCoefficients (decode c.cpu.mem (left c.cpu)) (decode c.cpu.mem (right c.cpu)) := by
  rw [decode_eq,decode_eq,decode_eq]
  unfold BlsFp6SubStandard.RISCV64.coefficients BlsFp6Sub.subtractCoefficients BlsFp2Sub.subtractCoefficients
  rw [r.words c 0 false,r.words c 0 true,r.words c 1 false,r.words c 1 true,r.words c 2 false,r.words c 2 true]
  rfl

attribute [local irreducible] finish

private theorem result {base : Addr} (c : Invocation base) {s : CPU} {d a b offset}
    (entry : Entered c.cpu s (site d a b) offset) (ctx : Context c s)
    (even : offset % 2 = 0) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (r : Run s) : ChildResult c s (finish s) (site d a b) (trace s) := by
  let i := invoke c entry ctx even apart ca cb
  obtain ⟨path, done⟩ := embed_subtract ctx entry.pc r.linked
  refine ⟨path, done, ⟨?_, ?_⟩, r.pc i, r.registers i 2 (by decide),
    fun reg h => r.registers i reg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
  · let u := decode s.mem ((layout c.cpu).field a.group a.index)
    let v := decode s.mem ((layout c.cpu).field b.group b.index)
    have h := computed i r
    change decode (finish s).mem (destination s) =
      BlsFp6Sub.subtractCoefficients (decode s.mem (left s)) (decode s.mem (right s)) at h
    unfold left right destination at h
    rw [entry.argument0 (.source a) rfl, entry.argument1 (.source b) rfl, entry.argument2 (.target d) rfl] at h
    change _ = BlsFp6Mul.fromFp6 (BlsFp6Mul.toFp6
      (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes - BlsFp6Mul.toFp6
      (readFp6 s.mem ((layout c.cpu).address b.group b.index)).bytes)
    exact (congrArg BlsFp6Sub.Coefficients.values h).trans
      ((BlsFp6Sub.coefficients_reference u v ca cb).trans (BlsFp12Mul.value_sub _ _ ca cb).symm)
  · intro p away outside
    apply r.frame i p
    rintro (nested | hit)
    · exact away (nested_stack_inside c entry 64 (by decide) p nested)
    · change (destination s).Contains p at hit
      unfold destination at hit
      rw [entry.argument2 (.target d) rfl] at hit
      exact outside hit

private theorem together {x y : Addr} (eq : x = y) (l : Resources x) (r : Resources y)
    (a : Run l.cpu) (b : Run r.cpu) (same : SamePublic l.cpu r.cpu) : trace l.cpu = trace r.cpu := by
  subst y
  exact BlsFp6SubStandard.RISCV64.paired l r a b same

theorem pair {base : Addr} (c d : Invocation base) (target : Destination) (a b : Operand)
    {s t : CPU} {offset} (apart : (site target a b).disjoint = true)
    (l : Entered c.cpu s (site target a b) offset) (r : Entered d.cpu t (site target a b) offset)
    (ctxL : Context c s) (ctxR : Context d t) (even : offset % 2 = 0)
    (la : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) t.mem a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) t.mem b.group b.index).canonical)
    (same : SamePublic s t) :
    ∃ outL outR events, events.length ≤ BlsFp6SubStandard.RISCV64.stepCount ∧
      ChildResult c s outL (site target a b) events ∧ ChildResult d t outR (site target a b) events := by
  let x := invoke c l ctxL even apart la lb
  let y := invoke d r ctxR even apart ra rb
  have u := BlsFp6SubStandard.RISCV64.run x
  have v := BlsFp6SubStandard.RISCV64.run y
  have eq : trace s = trace t := together (x.pc.symm.trans (same.pc.trans y.pc)) x y u v same
  exact ⟨_, _, trace s, (BlsFp6SubStandard.RISCV64.trace_size s).le,
    result c l ctxL even apart la lb u, eq.symm ▸ result d r ctxR even apart ra rb v⟩

end Crypto.BlsFp12MulStandard.RISCV64.Sub
