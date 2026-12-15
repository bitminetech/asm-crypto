import Proofs.BlsFp12MulStandard.RISCVChildSupport
import Proofs.BlsFp6MulStandard.RISCVPaired

namespace Crypto.BlsFp12MulStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFpPow.RISCV64.Standard (Window ReadSame)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (decode_canonical)

theorem apart_fields {l : Layout} (v : l.Valid) {dst : Destination} {op : Operand}
    (apart : op.apart dst = true) :
    (l.field op.group op.index).Disjoint (l.field dst.group dst.index) := by
  apply fields_disjoint v (by simp [Destination.writable])
  cases op <;> cases dst <;>
    simp_all [Operand.apart, Operand.group, Operand.index, Destination.group, Destination.index]
  all_goals exact Ne.symm (by assumption)

namespace Product

private abbrev site (d : Destination) (a b : Operand) : Site := ⟨d, .multiply a b⟩

private def src (a b : Operand) (hi : Bool) : Operand := if hi then b else a

private theorem reduced_input (m : Arm64.Memory) (p : Addr) (i : Fin 3)
    (good : BlsFp6Mul.canonical (readFp6 m p).bytes) :
    BlsFp6Mul.reduced
      ((BlsFpMul.RISCV64.readLimbs m (p + BitVec.ofNat 64 (96 * i.val))).value,
       (BlsFpMul.RISCV64.readLimbs m (p + BitVec.ofNat 64 (96 * i.val) + 48#64)).value) := by
  have h := good i
  fin_cases i <;> simp only [readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.readFp2, BlsFp6Mul.coefficients,
    BlsFp6MulV.representative, BlsFp6Neg.Coefficients.bytes, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words, BlsFp6Neg.coefficientRegion, BlsFp6Neg.coefficientOffset,
    BlsFp2Add.Coefficients.values] at h
  all_goals exact h


set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private theorem source_address {origin s : CPU} {off d a b}
    (entry : Entered origin s (site d a b) off) (hi : Bool) :
    (BlsFp6MulStandard.RISCV64.layout s).inputBase hi =
      (layout origin).address (src a b hi).group (src a b hi).index := by
  cases hi
  · exact entry.argument0 (.source a) rfl
  · exact entry.argument1 (.source b) rfl

private theorem child_frame {origin s : CPU} {off d a b}
    (entry : Entered origin s (site d a b) off) :
    BlsFp6MulStandard.RISCV64.frame s = (layout origin).child := by
  rw [child_stack]
  change (⟨s.reg 2#5 - 1840#64, 1840⟩ : Region) = _
  rw [entry.pointers.work]

private def invoke {base : Addr} (c : Invocation base) {s : CPU} {off d a b}
    (entry : Entered c.cpu s (site d a b) off) (ctx : Context c s) (even : off % 2 = 0)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    BlsFp6MulStandard.RISCV64.Invocation (product c.cpu).pc := by
  let l := layout c.cpu
  let next := product c.cpu
  have input (hi) : BlsFp6MulStandard.RISCV64.inputArea s hi =
      l.field (src a b hi).group (src a b hi).index := by
    change (⟨(BlsFp6MulStandard.RISCV64.layout s).inputBase hi, 288⟩ : Region) = _
    rw [source_address entry]
    rfl
  have output : BlsFp6MulStandard.RISCV64.outputArea s = l.field d.group d.index := by
    change (⟨s.reg 12#5, 288⟩ : Region) = _
    rw [entry.argument2 (.target d) rfl]
    rfl
  have child := child_frame entry
  have place := multiply_image (s := s) (origin := c.cpu) entry.pc
  have valid := valid_layout c
  have dis (hi) : (BlsFp6MulStandard.RISCV64.inputArea s hi).Disjoint (BlsFp6MulStandard.RISCV64.outputArea s) := by
    rw [input, output]
    apply apart_fields valid
    cases hi
    · exact ((Bool.and_eq_true _ _).mp apart).1
    · exact ((Bool.and_eq_true _ _).mp apart).2
  have inside (op : Operand) (p : Addr) (hit : (l.field op.group op.index).Contains p) :
      (scope c.cpu).protected p := by
    have w := field_inside valid op.group op.index p hit
    cases op with
    | input => exact .inl (.inr (.inr (.inl w)))
    | other => exact .inl (.inr (.inr (.inr w)))
    | scratch => exact .inr (.inr (work_inside c p w))
    | sums => exact .inr (.inr (sums_inside c p w))
    | result => exact .inr (.inl w)
  have parentScope (p : Addr) (h : (BlsFp6MulStandard.RISCV64.scope s).exclusive p) :
      (scope c.cpu).exclusive p :=
    h.elim (fun dst => output_exclusive c d p (output ▸ dst))
      (fun stack => .inr (child_inside c p (child ▸ stack)))
  have arithmetic_eq (op) : BlsFp6MulStandard.RISCV64.arithmeticPool s op = arithmeticPool c.cpu op := by
    have pc : s.pc = next.pc := entry.pc
    cases op <;> simp only [BlsFp6MulStandard.RISCV64.arithmeticPool, arithmeticPool,
      BlsFp2MulStandard.RISCV64.constants, BlsFp6MulStandard.RISCV64.anchor, pc] <;> rfl
  have arith (op) : ReadSame s.mem c.cpu.mem (arithmeticPool c.cpu op) :=
    fun p h => ctx.constant p (.inl ⟨op, h⟩)

  have constants_at (p : Addr) (h : BlsFp6MulStandard.RISCV64.constants s p) : constants c.cpu p := by
    obtain ⟨op, h⟩ := h
    rw [arithmetic_eq] at h
    exact .inl ⟨op, h⟩
  have endpoint := frame_base_end (c.cpu.reg 2) 1264 (by have := c.stackAvailable; unfold stackBytes at *; omega)
  refine {
    cpu := s
    pc := entry.pc
    mapped := ⟨fun i => place i ▸ ctx.mapped.code (.multiply i),
      fun i => place i ▸ ctx.mapped.exec (.multiply i),
      fun i => place i ▸ ctx.mapped.aligned (.multiply i)⟩
    placement := fun i => place i ▸ ctx.placement (.multiply i)
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := fun hi => (input hi).symm ▸ field_window c _ _
    output := output.symm ▸ field_window c d.group d.index
    arithmetic := fun op => by rw [arithmetic_eq]; exact c.arithmetic op
    arithmeticMatch := fun op => by
      rw [arithmetic_eq]
      exact ((arith op).limbs (c.arithmetic op).extent (by cases op <;> exact of_decide_eq_true rfl)).trans
        (c.arithmeticMatch op)
    arithmeticInverse := by
      rw [arithmetic_eq]
      exact ((arith .multiply).word (c.arithmetic .multiply).extent 48 (by decide : 48 + 8 ≤ 56)).trans
        (c.arithmeticInverse)
    inputOutput := dis
    inputStack := ?_
    outputStack := ?_
    separated := ?_
    readInput := ?_
    readOutput := fun p h => ctx.canRead p
      ((output_exclusive c d p (output ▸ h)).elim (c.readOutput p) (c.readStack p))
    writeOutput := fun p h => ctx.canWrite p
      ((output_exclusive c d p (output ▸ h)).elim (c.writeOutput p) (c.writeStack p))
    readStack := fun p h => ctx.canRead p (c.readStack p (child_inside c p (child ▸ h)))
    writeStack := fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (child ▸ h)))
    readConstants := fun p h => ctx.canRead p (c.readConstants p (constants_at p h))
    inputReduced := ?_
    ambient := c.ambient
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p h => c.ambientConstantReadOnly p (constants_at p h)
    permissions := c.permissions.preserved ctx.permissions }
  · change (s.reg 1#5).toNat % 2 = 0
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod]
    have align : c.cpu.pc.toNat % 2 = 0 := c.mapped.aligned .wrapper
    rw [align, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    omega
  · change (s.reg 2#5).toNat % 16 = 0
    rw [entry.pointers.work]
    have aligned := c.stackAligned
    change (c.cpu.reg 2 - 1264#64).toNat % 16 = 0
    omega
  · change 1840 ≤ (s.reg 2#5).toNat
    rw [entry.pointers.work]
    have enough := c.stackAvailable
    change 3104 ≤ (c.cpu.reg 2).toNat at enough
    change 1840 ≤ (c.cpu.reg 2 - 1264#64).toNat
    omega
  · rw [child]
    exact c.stackRAM.prefix (by decide)
  · intro hi
    rw [input, child]
    exact fun p hit => valid.childApart _ p ⟨hit.2, field_inside valid _ _ p hit.1⟩
  · rw [output, child]
    exact fun p hit => valid.childApart _ p ⟨hit.2, field_inside valid _ _ p hit.1⟩
  · intro p exclusive shared
    rcases shared with ⟨i, code⟩ | cons | src
    · exact c.separated p (parentScope p exclusive) (.inl ⟨.multiply i, by
        unfold BlsFp6MulStandard.RISCV64.Image.region at code
        change (⟨(Image.multiply i).address c.cpu, _⟩ : Region).Contains p
        rwa [← place]⟩)
    · exact c.separated p (parentScope p exclusive) (.inr (.inl (constants_at p cons)))
    · obtain ⟨hi, src⟩ := src
      rcases exclusive with dst | stack
      · exact dis hi p ⟨src, dst⟩
      · rw [input] at src
        exact valid.childApart _ p ⟨child ▸ stack, field_inside valid _ _ p src⟩
  · intro hi p h
    apply ctx.canRead
    rw [input] at h
    have w := field_inside valid (src a b hi).group (src a b hi).index p h
    generalize src a b hi = z at w
    cases z with
    | other => exact c.readOther p w
    | input => exact c.readInput p w
    | result => exact c.readOutput p w
    | scratch => exact c.readStack p (work_inside c p w)
    | sums => exact c.readStack p (sums_inside c p w)
  · rintro ⟨hi, j⟩
    change BlsFp6Mul.reduced
      ((BlsFpMul.RISCV64.readLimbs s.mem ((BlsFp6MulStandard.RISCV64.layout s).inputBase hi + BitVec.ofNat 64 (96 * j.val))).value,
       (BlsFpMul.RISCV64.readLimbs s.mem ((BlsFp6MulStandard.RISCV64.layout s).inputBase hi + BitVec.ofNat 64 (96 * j.val) + 48#64)).value)
    rw [source_address entry]
    apply reduced_input
    cases hi
    · exact (decode_canonical _).mpr ca
    · exact (decode_canonical _).mpr cb
  · intro p h
    apply c.ambientIncludes p
    rcases h with shared | exclusive
    · rcases shared with ⟨i, code⟩ | fixed | source
      · exact .inl (.inl ⟨.multiply i, by
          unfold BlsFp6MulStandard.RISCV64.Image.region at code
          change (⟨(Image.multiply i).address c.cpu, _⟩ : Region).Contains p
          rwa [← place]⟩)
      · exact .inl (.inr (.inl (constants_at p fixed)))
      · obtain ⟨hi, h⟩ := source
        exact inside (src a b hi) p (input hi ▸ h)
    · exact .inr (parentScope p exclusive)

private theorem result {base : Addr} (c : Invocation base) {s t : CPU} {off d a b trace}
    (entry : Entered c.cpu s (site d a b) off) (ctx : Context c s) (even : off % 2 = 0)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (path : BlsFp6MulStandard.RISCV64.Native (invoke c entry ctx even apart ca cb) s trace t)
    (r : BlsFp6MulStandard.RISCV64.SerialResult (invoke c entry ctx even apart ca cb) t) :
    ChildResult c s t (site d a b) trace := by
  obtain ⟨walk, done⟩ := embed_multiply ctx entry.pc path
  refine ⟨walk, done, ⟨?_, ?_⟩, r.returns, r.stack, r.regs⟩
  · have v := r.value
    change (readFp6 t.mem (s.reg 12#5)).values = BlsFp6Mul.ethlibReference (readFp6 s.mem (s.reg 10#5)).bytes
      (readFp6 s.mem (s.reg 11#5)).bytes at v
    rw [entry.argument2 (.target d) rfl, entry.argument0 (.source a) rfl, entry.argument1 (.source b) rfl] at v
    exact v
  · intro p away outside
    apply r.frame p
    · change ¬(BlsFp6MulStandard.RISCV64.frame s).Contains p
      rwa [child_frame entry]
    · change ¬(⟨s.reg 12#5, 288⟩ : Region).Contains p
      rw [entry.argument2 (.target d) rfl]
      exact outside

private theorem pair_invocations {base base' : Addr} (fixed : base = base')
    (one : BlsFp6MulStandard.RISCV64.Invocation base) (two : BlsFp6MulStandard.RISCV64.Invocation base')
    (same : BlsFp6MulStandard.RISCV64.Public one.cpu two.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp6MulStandard.RISCV64.instructionBound ∧
      BlsFp6MulStandard.RISCV64.Native one one.cpu trace outL ∧
      BlsFp6MulStandard.RISCV64.Native two two.cpu trace outR ∧
      BlsFp6MulStandard.RISCV64.SerialResult one outL ∧ BlsFp6MulStandard.RISCV64.SerialResult two outR := by
  cases fixed
  exact BlsFp6MulStandard.RISCV64.paired one two same


theorem pair {base : Addr} (c d : Invocation base) {s t : CPU} {off : Nat} (dst : Destination) (a b : Operand)
    (apart : (site dst a b).disjoint = true)
    (left : Entered c.cpu s (site dst a b) off) (right : Entered d.cpu t (site dst a b) off)
    (ctxL : Context c s) (ctxR : Context d t) (even : off % 2 = 0)
    (la : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) t.mem a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) t.mem b.group b.index).canonical)
    (samePC : c.cpu.pc = d.cpu.pc) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ BlsFp6MulStandard.RISCV64.instructionBound ∧
      ChildResult c s outL (site dst a b) events ∧ ChildResult d t outR (site dst a b) events := by
  have fixed : (product c.cpu).pc = (product d.cpu).pc :=
    congrArg (fun p => p + BitVec.ofInt 64 riscvMulDelta) samePC
  let one := invoke c left ctxL even apart la lb
  let two := invoke d right ctxR even apart ra rb
  have same : BlsFp6MulStandard.RISCV64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [left.argument0 (.source a) rfl, right.argument0 (.source a) rfl, sameLayout]
    · rw [left.argument1 (.source b) rfl, right.argument1 (.source b) rfl, sameLayout]
    · rw [left.argument2 (.target dst) rfl, right.argument2 (.target dst) rfl, sameLayout]
    · change s.reg 2#5 = t.reg 2#5
      rw [left.pointers.work, right.pointers.work]
      exact congrArg (fun l : Layout => l.base .scratch) sameLayout
    · change s.reg 1#5 = t.reg 1#5
      rw [left.link, right.link, samePC]
  obtain ⟨outL, outR, events, bound, walkL, walkR, rL, rR⟩ := pair_invocations fixed one two same
  exact ⟨outL, outR, events, bound, result c left ctxL even apart la lb walkL rL,
    result d right ctxR even apart ra rb walkR rR⟩

end Product
end Crypto.BlsFp12MulStandard.RISCV64
