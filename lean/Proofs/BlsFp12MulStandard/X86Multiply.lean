import Proofs.BlsFp2SignBit.X86StandardLinked
import Proofs.BlsFp12MulStandard.X86ChildSupport
import Proofs.BlsFp12MulStandard.X86Schedule
import Proofs.BlsFp6MulStandard.X86Paired

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]
scoped instance : BlsFp6Inverse.X86_64.FeatureProfile := ⟨hasADX⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.Keccak256 (byteLength)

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

open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.BlsFp6Inverse.X86_64 (weaken_replay)
open Crypto.X86_64 (Event)
set_option maxRecDepth 24000
set_option maxHeartbeats 600000
theorem weaken {a b : Authority} (subset : Subset a b) {start curr out : Cpu} {events : List Event}
    (path : BlsFp6MulStandard.X86_64.Path start a curr events out) :
    BlsFp6MulStandard.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | localSegment head _ ih => exact .localSegment (field_weaken subset head) ih
  | call site offset live fetched placed target grants _ ih =>
    exact .call site offset live fetched placed target (permits_weaken subset grants) ih
  | multiply located head _ ih => exact .multiply located (weaken_replay subset head) ih
  | add located head _ ih => exact .add located (weaken_replay subset head) ih
  | subtract located head _ ih => exact .subtract located (weaken_replay subset head) ih
  | nonresidue located head _ ih => exact .nonresidue located (weaken_replay subset head) ih

private theorem stack {origin entry : Cpu} {off : Nat} {d : Destination} {a b : Operand} (h : Entered origin entry (site d a b) off) :
    BlsFp6MulStandard.X86_64.frame entry = regionSlice (frame origin) 0 1704 := by
  change (⟨entry.regs.get .rsp - 1704#64, 1704⟩ : Region) = _
  rw [h.sp]
  change (⟨origin.regs.get .rsp - 1208#64 - 8#64 - 1704#64, 1704⟩ : Region) = _
  rw [BitVec.sub_sub, BitVec.sub_sub]
  simp only [regionSlice, BitVec.add_zero]
  rfl

theorem stack_in_child {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {d : Destination} {a b : Operand}
    (h : Entered c.cpu s (site d a b) off) (p : Val) (hit : (BlsFp6MulStandard.X86_64.frame s).Contains p) :
    (layout c.cpu).child.Contains p := by
  rw [stack h] at hit
  rw [child_slice]
  have loc : regionSlice (frame c.cpu) 0 1704 = regionSlice (regionSlice (frame c.cpu) 0 1712) 0 1704 := by
    simp [regionSlice]
  rw [loc] at hit
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by decide : 0 + 1712 ≤ 2920))
    (by decide : 0 + 1704 ≤ 1712) p hit

def authority {base : Val} (c : Invocation base) (s : Cpu) :=
  childAuthority c.authority (BlsFp6MulStandard.X86_64.scope s)

private theorem constant_limbs {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s)
    (area : Region) (valid : area.Valid) (fits : 48 ≤ area.bytes)
    (range : ∀ p, (⟨area.base, 48⟩ : Region).Contains p → constants c.cpu p) :
    readLimbs s.mem area.base = readLimbs c.cpu.mem area.base := by
  rw [limbs_view, limbs_view]
  apply words_agree
  · change area.base.toNat + 48 ≤ 2^64
    have bound := valid
    change area.base.toNat + area.bytes ≤ 2^64 at bound
    omega
  · exact fun p held => ctx.constants p (range p held)

private theorem nested_wrapper {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {d : Destination} {a b : Operand}
    (entry : Entered c.cpu s (site d a b) off) :
    s.rip = (product c.cpu).rip := entry.pc

theorem product_callee_addr {origin s : Cpu} {off : Nat} {d : Destination} {a b : Operand} (entry : Entered origin s (site d a b) off)
    (image : BlsFp6MulStandard.X86_64.Image) :
    image.address s = (Image.multiply image).address origin :=
  multiply_address entry.pc image

private theorem callee_base {base : Val} (c : Invocation base) {s : Cpu} {off : Nat} {d : Destination} {a b : Operand}
    (entry : Entered c.cpu s (site d a b) off) (op : BlsFp6MulStandard.Operation) :
    canonical (BlsFp6MulStandard.X86_64.callee ⟨0, op⟩ ((product c.cpu).rip)) = true := by
  have code (i : BlsFp6MulStandard.X86_64.Image) (h : 0 < byteLength i.bytes) :
      canonical (i.address s) = true := by
    rw [product_callee_addr entry i]
    have allowed := ((c.codeRights (.multiply i)).code 0 h).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed
  change canonical (BlsFp6MulStandard.X86_64.callee ⟨0, op⟩ (product c.cpu).rip) = true
  rw [← nested_wrapper c entry]
  cases op
  · exact code (.multiply .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.add .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.subtract .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.nonresidue .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)

private theorem product_resume_valid {base : Val} (c : Invocation base)
    (site : BlsFp6MulStandard.Site × Nat) (member : site ∈ BlsFp6MulStandard.X86_64.stages) :
    canonical (BlsFp6MulStandard.X86_64.resume site.2 ((product c.cpu).rip)) = true := by
  have fits : ∀ t ∈ BlsFp6MulStandard.X86_64.stages, t.2 + 5 < byteLength BlsFp6MulStandard.X86_64.selectedInstructions := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have allowed := ((c.codeRights (.multiply .wrapper)).code (site.2 + 5) (fits site member)).1
  change canonical ((product c.cpu).rip + BitVec.ofNat 64 (site.2 + 5)) = true at allowed
  exact allowed

private theorem reduced_input (m : Mem) (p : Val) (i : Fin 3)
    (good : BlsFp6Mul.canonical (BlsFp6Neg.readFp6 (byteView m) p).bytes) :
    BlsFp6Mul.reduced
      ((readLimbs m (p + BitVec.ofNat 64 (96 * i.val))).value,
       (readLimbs m (p + BitVec.ofNat 64 (96 * i.val) + 48#64)).value) := by
  have h := good i
  rw [limbs_view, limbs_view]
  fin_cases i <;> simp only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.readFp2,
    BlsFp6Mul.coefficients, BlsFp6MulV.representative, BlsFp6Neg.Coefficients.bytes,
    BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.coefficientOffset, BlsFp2Add.Coefficients.values] at h
  all_goals exact h


private theorem source_address {origin s : Cpu} {off d a b}
    (entry : Entered origin s (site d a b) off) (hi : Bool) :
    (BlsFp6MulStandard.X86_64.layout s).inputBase hi =
      (layout origin).address (src a b hi).group (src a b hi).index := by
  cases hi
  · exact entry.arg0 (.source a) rfl
  · exact entry.arg1 (.source b) rfl

private def invoke {base : Val} (c : Invocation base) {s : Cpu} {off d a b}
    (entry : Entered c.cpu s (site d a b) off) (ctx : Context c.cpu s)
    (member : (site d a b, off) ∈ stages) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical) :
    BlsFp6MulStandard.X86_64.Invocation (product c.cpu).rip := by
  let l := layout c.cpu
  let sextic := product c.cpu
  let auth := authority c s
  have input (hi) : BlsFp6MulStandard.X86_64.inputArea s hi =
      l.field (src a b hi).group (src a b hi).index := by
    change (⟨(BlsFp6MulStandard.X86_64.layout s).inputBase hi, 288⟩ : Region) = _
    rw [source_address entry]
    rfl
  have output : BlsFp6MulStandard.X86_64.outputArea s = l.field d.group d.index := by
    change (⟨s.regs.get .rdx, 288⟩ : Region) = _
    rw [entry.arg2 (.target d) rfl]
    rfl
  have child := stack entry
  have sourceFit := valid_layout c
  have shape := product_callee_addr entry
  have inside (p : Val) (hit : (BlsFp6MulStandard.X86_64.frame s).Contains p) :
      (frame c.cpu).Contains p := child_inside c p (stack_in_child c entry p hit)
  have dis (hi) : (BlsFp6MulStandard.X86_64.inputArea s hi).Disjoint (BlsFp6MulStandard.X86_64.outputArea s) := by
    rw [input, output]
    apply apart_fields sourceFit
    cases hi
    · exact ((Bool.and_eq_true _ _).mp apart).1
    · exact ((Bool.and_eq_true _ _).mp apart).2
  have writes (p : Val) (hit : (BlsFp6MulStandard.X86_64.outputArea s).Contains p) :
      (scope c.cpu).exclusive p := output_exclusive c d p (output ▸ hit)
  have rights (p : Val) (h : (BlsFp6MulStandard.X86_64.scope s).exclusive p) :
      (scope c.cpu).exclusive p := h.elim (writes p) (fun h => .inr (inside p h))
  have arithmetic_eq (op) : BlsFp6MulStandard.X86_64.arithmeticPool s op = arithmeticPool c.cpu op := by
    have pc : s.rip = sextic.rip := entry.pc
    cases op <;> simp only [BlsFp6MulStandard.X86_64.arithmeticPool, arithmeticPool,
      BlsFp2MulStandard.X86_64.poolRegion, BlsFp6MulStandard.X86_64.anchor, pc] <;> rfl
  have constIn (p : Val) (h : BlsFp6MulStandard.X86_64.constants s p) : constants c.cpu p := by
    obtain ⟨op,h⟩ := h
    exact .inl ⟨op, by rw [arithmetic_eq] at h; exact h⟩
  have codeInside (i : BlsFp6MulStandard.X86_64.Image) (p : Val) (h : (BlsFp6MulStandard.X86_64.Image.region s i).Contains p) :
      (scope c.cpu).shared p := by
    exact .inl ⟨.multiply i, by
      unfold BlsFp6MulStandard.X86_64.Image.region at h
      change (⟨(Image.multiply i).address c.cpu, _⟩ : Region).Contains p
      rwa [shape i] at h⟩
  have incoming : BlsFp6MulStandard.X86_64.incoming s = regionSlice (frame c.cpu) 1704 8 := link_slice entry
  have cap := frame_base_end (c.cpu.regs.get .rsp) 1216 (by have := c.stackAvailable; unfold stackBytes at *; omega)
  have childSP : s.regs.get .rsp = c.cpu.regs.get .rsp - 1216#64 := by
    rw [entry.sp]
    change c.cpu.regs.get .rsp - 1208#64 - 8#64 = _
    rw [BitVec.sub_sub]
    rfl
  have arith_size : (arithmeticPool c.cpu .multiply).bytes = 56 := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> rfl
  have arith_fits (op) : 48 ≤ (arithmeticPool c.cpu op).bytes := by
    cases op <;> first | exact Nat.le_refl 48 | rw [arith_size]; decide
  have arith_read (op) (p : Val) (held : (⟨(arithmeticPool c.cpu op).base, 48⟩ : Region).Contains p) :
      constants c.cpu p := by
    have h := held.2
    change p.toNat < (arithmeticPool c.cpu op).base.toNat + 48 at h
    exact .inl ⟨op, held.1, Nat.lt_of_lt_of_le h (Nat.add_le_add_left (arith_fits op) _)⟩
  have codeGrant (i : BlsFp6MulStandard.X86_64.Image) :
      Crypto.Poly1305.X86_64.CodeAuthority i.bytes (i.address s) auth := by
    rw [shape i]
    have held := c.codeRights (.multiply i)
    refine ⟨?_, fun p claim => held.separate p claim.1 ∘ And.left⟩
    intro offset fits
    obtain ⟨canonical, grant⟩ := held.code offset fits
    refine ⟨canonical, grant, .inl (.inl ⟨i, ?_⟩)⟩
    unfold BlsFp6MulStandard.X86_64.Image.region
    rw [shape i]
    exact caller_region_contains_offset (Image.region c.cpu (.multiply i)) (c.codeValid (.multiply i)) offset fits
  refine {
    cpu := s
    authority := auth
    pc := entry.pc
    live := entry.live
    codeLoaded := fun i => shape i ▸ ctx.mapped (.multiply i)
    codeRights := codeGrant
    codeValid := fun i => ?_
    permissions := child_scoped _ _
    wx := fun p ex wr => c.wx p ex.1 wr.1
    stackAvailable := ?_
    stackAligned := ?_
    inputAligned := ?_
    outputAligned := ?_
    inputValid := fun hi => (input hi).symm ▸ field_valid sourceFit _ _
    outputValid := output.symm ▸ field_valid sourceFit d.group d.index
    incomingValid := incoming.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704 + 8 ≤ 2920)
    arithmeticValid := fun op => by rw [arithmetic_eq]; exact c.arithmeticValid op
    arithmeticMatch := fun op => by
      rw [arithmetic_eq]
      exact (constant_limbs c ctx _ (c.arithmeticValid op) (arith_fits op)
        (arith_read op)).trans (c.arithmeticMatch op)
    arithmeticInverse := by
      rw [arithmetic_eq, ← c.arithmeticInverse, byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro i
      apply ctx.constants
      refine .inl ⟨.multiply, ?_⟩
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (c.arithmeticValid .multiply) _ (by rw [arith_size]; omega)
    readOutput := fun p hit => by
      have grant := (writes p hit).elim (c.readOutput p) (c.readStack p)
      exact ⟨grant.1, grant.2, .inr (.inl hit)⟩
    inputOutput := dis
    inputStack := ?_
    outputStack := ?_
    separated := ?_
    canonicalTarget := ?_
    canonicalLink := ?_
    returnCanonical := ?_
    readInput := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    readIncoming := ?_
    readConstants := ?_
    reduced := ?_ }
  · unfold BlsFp6MulStandard.X86_64.Image.region
    rw [shape i]
    exact c.codeValid (.multiply i)
  · rw [childSP]
    have available := c.stackAvailable
    change 2920 ≤ (c.cpu.regs.get .rsp).toNat at available
    change 1704 ≤ (c.cpu.regs.get .rsp - 1216#64).toNat
    omega
  · rw [childSP]
    have aligned := c.stackAligned
    change (c.cpu.regs.get .rsp - 1216#64).toNat % 16 = 8
    omega
  · intro hi
    rw [source_address entry]
    exact field_aligned c _ _
  · change (s.regs.get .rdx).toNat % 8 = 0
    rw [entry.arg2 (.target d) rfl]
    exact field_aligned c _ _
  · intro hi
    rw [input]
    exact fun p h => sourceFit.childApart _ p
      ⟨stack_in_child c entry p h.2, field_inside sourceFit _ _ p h.1⟩
  · rw [output]
    exact fun p h => sourceFit.childApart _ p
      ⟨stack_in_child c entry p h.2, field_inside sourceFit _ _ p h.1⟩
  · intro p exclusive shared
    rcases shared with ⟨i, code⟩ | fixed | link | src
    · exact c.separated p (rights p exclusive) (codeInside i p code)
    · exact c.separated p (rights p exclusive) (.inr (.inl (constIn p fixed)))
    · rcases exclusive with dst | stack
      · exact sourceFit.childApart d.group p
          ⟨link_inside (c := c) entry p link, field_inside sourceFit d.group d.index p (output ▸ dst)⟩
      · rw [child] at stack
        rw [incoming] at link
        exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
          (by decide : 0 + 1704 ≤ 1704) (by decide : 1704 + 8 ≤ 2920) p ⟨stack, link⟩
    · obtain ⟨hi, srcHit⟩ := src
      rcases exclusive with dst | stack
      · exact dis hi p ⟨srcHit, dst⟩
      · rw [input] at srcHit
        exact sourceFit.childApart _ p
          ⟨stack_in_child c entry p stack, field_inside sourceFit _ _ p srcHit⟩
  · intro site _
    exact callee_base c entry site.1.operation
  · intro site held
    exact product_resume_valid c site held
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [entry.continuation, c.pc]
    exact c.canonicalLink (site d a b, off) member
  · intro hi p hit
    have grant := read_operand c (src a b hi) p (input hi ▸ hit)
    exact ⟨grant.1, grant.2, .inl (.inr (.inr (.inr ⟨hi, hit⟩)))⟩
  · intro p hit
    have grant := c.readStack p (inside p hit)
    exact ⟨grant.1, grant.2, .inr (.inr hit)⟩
  · intro p hit
    have grant := c.writeStack p (inside p hit)
    exact ⟨grant.1, grant.2, .inr hit⟩
  · intro p hit
    have grant := write_destination c d p (output ▸ hit)
    exact ⟨grant.1, grant.2, .inl hit⟩
  · intro p hit
    have grant := c.readStack p (child_inside c p (link_inside (c := c) entry p hit))
    exact ⟨grant.1, grant.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have grant := c.readConstants p (constIn p hit)
    exact ⟨grant.1, grant.2, .inl (.inr (.inl hit))⟩
  · rintro ⟨hi, j⟩
    change BlsFp6Mul.reduced
      ((BlsFpMul.X86_64.readLimbs s.mem ((BlsFp6MulStandard.X86_64.layout s).inputBase hi + BitVec.ofNat 64 (96 * j.val))).value,
       (BlsFpMul.X86_64.readLimbs s.mem ((BlsFp6MulStandard.X86_64.layout s).inputBase hi + BitVec.ofNat 64 (96 * j.val) + 48#64)).value)
    rw [source_address entry]
    apply reduced_input
    cases hi
    · exact (decode_canonical _).mpr ca
    · exact (decode_canonical _).mpr cb

private theorem result {base : Val} (c : Invocation base) {s t : Cpu} {off d a b trace}
    (entry : Entered c.cpu s (site d a b) off) (ctx : Context c.cpu s)
    (member : (site d a b, off) ∈ stages) (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical)
    (path : BlsFp6MulStandard.X86_64.Path s (authority c s) s trace t)
    (r : BlsFp6MulStandard.X86_64.SerialResult (invoke c entry ctx member apart ca cb) t) :
    ChildResult c s t (site d a b) trace := by
  have subset : Subset (authority c s) c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have whole : Path c.cpu c.authority s trace t := by
    simpa only [List.append_nil] using Path.multiply entry.pc (weaken subset path) (.nil _)
  refine ⟨whole, ⟨?_, ?_⟩, r.returns, r.stack, r.live, r.saved⟩
  · have v := r.value
    change (readFp6 (byteView t.mem) (s.regs.get .rdx)).values =
      BlsFp6Mul.ethlibReference (readFp6 (byteView s.mem) (s.regs.get .rdi)).bytes
        (readFp6 (byteView s.mem) (s.regs.get .rsi)).bytes at v
    rw [entry.arg2 (.target d) rfl, entry.arg0 (.source a) rfl, entry.arg1 (.source b) rfl] at v
    exact v
  · intro p childAway outputAway
    apply congrArg (fun value => some (none, value))
    apply r.frame p
    · exact fun h => childAway (stack_in_child c entry p h)
    · change ¬(⟨s.regs.get .rdx, 288⟩ : Region).Contains p
      rw [entry.arg2 (.target d) rfl]
      exact outputAway

private theorem pair_invocations {base base' : Val} (fixed : base = base')
    (one : BlsFp6MulStandard.X86_64.Invocation base) (two : BlsFp6MulStandard.X86_64.Invocation base')
    (same : BlsFp6MulStandard.X86_64.Public one.cpu two.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp6MulStandard.X86_64.instructionBound ∧
      BlsFp6MulStandard.X86_64.Path one.cpu one.authority one.cpu trace outL ∧
      BlsFp6MulStandard.X86_64.Path two.cpu two.authority two.cpu trace outR ∧
      BlsFp6MulStandard.X86_64.SerialResult one outL ∧ BlsFp6MulStandard.X86_64.SerialResult two outR := by
  cases fixed
  exact BlsFp6MulStandard.X86_64.paired one two same

theorem pair {base : Val} (c d : Invocation base) {s t : Cpu} {off : Nat} (dst : Destination) (a b : Operand)
    (apart : (site dst a b).disjoint = true)
    (left : Entered c.cpu s (site dst a b) off) (right : Entered d.cpu t (site dst a b) off)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t) (member : (site dst a b, off) ∈ stages)
    (la : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) (byteView t.mem) a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) (byteView t.mem) b.group b.index).canonical)
    (samePC : c.cpu.rip = d.cpu.rip) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ BlsFp6MulStandard.X86_64.instructionBound ∧
      ChildResult c s outL (site dst a b) events ∧ ChildResult d t outR (site dst a b) events := by
  have fixed : (product c.cpu).rip = (product d.cpu).rip :=
    congrArg (fun p => p + BitVec.ofInt 64 x86MulDelta) samePC
  let one := invoke c left ctxL member apart la lb
  let two := invoke d right ctxR member apart ra rb
  have same : BlsFp6MulStandard.X86_64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [left.arg0 (.source a) rfl, right.arg0 (.source a) rfl, sameLayout]
    · rw [left.arg1 (.source b) rfl, right.arg1 (.source b) rfl, sameLayout]
    · rw [left.arg2 (.target dst) rfl, right.arg2 (.target dst) rfl, sameLayout]
    · change s.regs.get .rsp = t.regs.get .rsp
      rw [left.sp, right.sp, sameLayout]
    · change s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
      rw [left.continuation, right.continuation, samePC]
  obtain ⟨outL, outR, events, bound, walkL, walkR, rL, rR⟩ := pair_invocations fixed one two same
  exact ⟨outL, outR, events, bound, result c left ctxL member apart la lb walkL rL,
    result d right ctxR member apart ra rb walkR rR⟩

end Product
end Crypto.BlsFp12MulStandard.X86_64
