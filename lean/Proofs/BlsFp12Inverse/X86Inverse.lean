import Proofs.BlsFp2SignBit.X86StandardLinked
import Proofs.BlsFp12Inverse.X86Context
import Proofs.BlsFp12Inverse.X86Schedule
import Proofs.BlsFp6Inverse.X86Paired

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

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

def inverseSite : Site := ⟨.scratch 1, .inverse (.scratch 0)⟩

abbrev SexticInvocation := BlsFp6Inverse.X86_64.Invocation

theorem inverse_input {origin entry : Cpu} {off : Nat} (h : Entered origin entry inverseSite off) :
    entry.regs.get .rdi = (layout origin).address .scratch 0 :=
  h.arg0 (.source (.scratch 0)) rfl

theorem inverse_output {origin entry : Cpu} {off : Nat} (h : Entered origin entry inverseSite off) :
    entry.regs.get .rsi = (layout origin).address .scratch 1 :=
  h.arg1 (.target (.scratch 1)) rfl

private theorem inverse_stack {origin entry : Cpu} {off : Nat} (h : Entered origin entry inverseSite off) :
    BlsFp6Inverse.X86_64.frame entry = regionSlice (frame origin) 0 1704 := by
  change (⟨entry.regs.get .rsp - 1704#64, 1704⟩ : Region) = _
  rw [h.sp]
  change (⟨origin.regs.get .rsp - 632#64 - 8#64 - 1704#64, 1704⟩ : Region) = _
  rw [BitVec.sub_sub, BitVec.sub_sub]
  simp only [regionSlice, BitVec.add_zero]
  rfl

theorem inverse_stack_in_child {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (h : Entered c.cpu s inverseSite off) (p : Val) (hit : (BlsFp6Inverse.X86_64.frame s).Contains p) :
    (layout c.cpu).child.Contains p := by
  rw [inverse_stack h] at hit
  rw [child_slice]
  have loc : regionSlice (frame c.cpu) 0 1704 = regionSlice (regionSlice (frame c.cpu) 0 1712) 0 1704 := by
    simp [regionSlice]
  rw [loc] at hit
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by decide : 0 + 1712 ≤ 2344))
    (by decide : 0 + 1704 ≤ 1712) p hit

def inverseAuthority {base : Val} (c : Invocation base) (s : Cpu) :=
  childAuthority c.authority (BlsFp6Inverse.X86_64.scope s)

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

private theorem nested_constant_base {origin s : Cpu} {off : Nat} (entry : Entered origin s inverseSite off) :
    BlsFp6Inverse.X86_64.inverseBase s = BlsFp6Inverse.X86_64.inverseBase (nested origin) := by
  have pc : s.rip = (nested origin).rip := entry.pc
  exact congrArg (fun p => p + BitVec.ofInt 64 (if hasADX then BlsFp6Inverse.x86ShaInverseDelta else BlsFp6Inverse.x86InverseDelta)) pc

private theorem nested_wrapper {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) :
    s.rip = (nested c.cpu).rip := entry.pc

theorem inverse_callee_addr {origin s : Cpu} {off : Nat} (entry : Entered origin s inverseSite off)
    (image : BlsFp6Inverse.X86_64.Image) :
    image.address s = (Image.inverse image).address origin :=
  inverse_address entry.pc image

private theorem callee_base {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) (op : BlsFp6Inverse.Operation) :
    canonical (BlsFp6Inverse.X86_64.callee ⟨0, op⟩ (inverseBase c.cpu)) = true := by
  have code (i : BlsFp6Inverse.X86_64.Image) (h : 0 < byteLength i.bytes) :
      canonical (i.address s) = true := by
    rw [inverse_callee_addr entry i]
    have allowed := ((c.codeRights (.inverse i)).code 0 h).1
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using allowed
  change canonical (BlsFp6Inverse.X86_64.callee ⟨0, op⟩ (nested c.cpu).rip) = true
  rw [← nested_wrapper c entry]
  cases op
  · exact code (.square .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.multiply .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.add .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.subtract .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.nonresidue .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)
  · exact code (.inverse .wrapper) (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)

private theorem inverse_resume_valid {base : Val} (c : Invocation base)
    (site : BlsFp6Inverse.Site × Nat) (member : site ∈ BlsFp6Inverse.X86_64.stages) :
    canonical (BlsFp6Inverse.X86_64.resume site.2 (inverseBase c.cpu)) = true := by
  have fits : ∀ t ∈ BlsFp6Inverse.X86_64.stages, t.2 + 5 < byteLength BlsFp6Inverse.X86_64.selectedInstructions := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel
  have allowed := ((c.codeRights (.inverse .wrapper)).code (site.2 + 5) (fits site member)).1
  change canonical ((nested c.cpu).rip + BitVec.ofNat 64 (site.2 + 5)) = true at allowed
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 7000000 in
noncomputable def inverse_invocation {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s)
    (member : (inverseSite, off) ∈ stages) (ready : (coefficients (layout c.cpu) (byteView s.mem) .scratch 0).canonical) :
    SexticInvocation (inverseBase c.cpu) := by
  let l := layout c.cpu
  let sextic := nested c.cpu
  let auth := inverseAuthority c s
  let sqBase := BlsFp6Inverse.X86_64.inverseBase sextic
  let pool := BlsFp2Inverse.X86_64.pool hasADX sqBase
  let exponent := BlsFp2Inverse.X86_64.exponentArea hasADX sqBase
  let one := BlsFp2Inverse.X86_64.oneArea hasADX sqBase
  have input : BlsFp6Inverse.X86_64.inputArea s = l.field .scratch 0 := by
    change (⟨s.regs.get .rdi, 288⟩ : Region) = _
    rw [inverse_input entry]
    rfl
  have output : BlsFp6Inverse.X86_64.outputArea s = l.field .scratch 1 := by
    change (⟨s.regs.get .rsi, 288⟩ : Region) = _
    rw [inverse_output entry]
    rfl
  have child := inverse_stack entry
  have sourceFit := valid_layout c
  have nestedConst := nested_constant_base entry
  have shape := inverse_callee_addr entry
  have inside (p : Val) (hit : (BlsFp6Inverse.X86_64.frame s).Contains p) :
      (frame c.cpu).Contains p := child_inside c p (inverse_stack_in_child c entry p hit)
  have reads (p : Val) (hit : (BlsFp6Inverse.X86_64.inputArea s).Contains p) :
      (frame c.cpu).Contains p := work_inside c p (field_inside sourceFit .scratch 0 p (input ▸ hit))
  have writes (p : Val) (hit : (BlsFp6Inverse.X86_64.outputArea s).Contains p) :
      (scope c.cpu).exclusive p := output_exclusive c (.scratch 1) p (output ▸ hit)
  have rights (p : Val) (h : (BlsFp6Inverse.X86_64.scope s).exclusive p) :
      (scope c.cpu).exclusive p := h.elim (writes p) (fun h => .inr (inside p h))
  have arithmetic_eq (op) : BlsFp6Inverse.X86_64.arithmeticPool s op = arithmeticPool c.cpu true op := by
    have pc : s.rip = sextic.rip := entry.pc
    cases op <;> simp only [BlsFp6Inverse.X86_64.arithmeticPool, arithmeticPool,
      BlsFp2MulStandard.X86_64.poolRegion, BlsFp6Inverse.X86_64.anchor, pc] <;> rfl
  have constIn (p : Val) (h : BlsFp6Inverse.X86_64.constants s p) : constants c.cpu p := by
    unfold BlsFp6Inverse.X86_64.constants at h
    rcases h with inner | ⟨op,h⟩
    · exact .inl (.inl (nestedConst ▸ inner))
    · exact .inl (.inr ⟨op, by rw [arithmetic_eq] at h; exact h⟩)
  have codeInside (i : BlsFp6Inverse.X86_64.Image) (p : Val) (h : (BlsFp6Inverse.X86_64.Image.region s i).Contains p) :
      (scope c.cpu).shared p := by
    exact .inl ⟨.inverse i, by
      unfold BlsFp6Inverse.X86_64.Image.region at h
      change (⟨(Image.inverse i).address c.cpu, _⟩ : Region).Contains p
      rwa [shape i] at h⟩
  have incoming : BlsFp6Inverse.X86_64.incoming s = regionSlice (frame c.cpu) 1704 8 := link_slice entry
  have cap := frame_base_end (c.cpu.regs.get .rsp) 640 (by have := c.stackAvailable; unfold stackBytes at *; omega)
  have childSP : s.regs.get .rsp = c.cpu.regs.get .rsp - 640#64 := by
    rw [entry.sp]
    change c.cpu.regs.get .rsp - 632#64 - 8#64 = _
    rw [BitVec.sub_sub]
    rfl
  have pool_size : pool.bytes = 56 := BlsFp6Inverse.X86_64.pool_bytes sextic
  have arith_size : (arithmeticPool c.cpu true .multiply).bytes = 56 := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> rfl
  have arith_fits (op) : 48 ≤ (arithmeticPool c.cpu true op).bytes := by
    cases op <;> first | exact Nat.le_refl 48 | rw [arith_size]; decide
  have arith_read (op) (p : Val) (held : (⟨(arithmeticPool c.cpu true op).base, 48⟩ : Region).Contains p) :
      constants c.cpu p := by
    have h := held.2
    change p.toNat < (arithmeticPool c.cpu true op).base.toNat + 48 at h
    exact .inl (.inr ⟨op, held.1, Nat.lt_of_lt_of_le h (Nat.add_le_add_left (arith_fits op) _)⟩)
  have poolRead (p : Val) (held : (⟨pool.base, 48⟩ : Region).Contains p) : constants c.cpu p := by
    have belongs : p.toNat < pool.base.toNat + 48 := held.2
    exact .inl (.inl (.inr (.inr (.inl ⟨held.1, by change p.toNat < pool.base.toNat + pool.bytes; rw [pool_size]; omega⟩))))
  have expRead (p : Val) (held : (⟨exponent.base, 48⟩ : Region).Contains p) : constants c.cpu p :=
    .inl (.inl (.inl held))
  have oneRead (p : Val) (held : (⟨one.base, 48⟩ : Region).Contains p) : constants c.cpu p :=
    .inl (.inl (.inr (.inl held)))
  have codeGrant (i : BlsFp6Inverse.X86_64.Image) :
      Crypto.Poly1305.X86_64.CodeAuthority i.bytes (i.address s) auth := by
    rw [shape i]
    have held := c.codeRights (.inverse i)
    refine ⟨?_, fun p claim => held.separate p claim.1 ∘ And.left⟩
    intro offset fits
    obtain ⟨canonical, grant⟩ := held.code offset fits
    refine ⟨canonical, grant, .inl (.inl ⟨i, ?_⟩)⟩
    unfold BlsFp6Inverse.X86_64.Image.region
    rw [shape i]
    exact caller_region_contains_offset (Image.region c.cpu (.inverse i)) (c.codeValid (.inverse i)) offset fits
  refine {
    cpu := s
    authority := auth
    pc := entry.pc
    live := entry.live
    codeLoaded := fun i => shape i ▸ ctx.mapped (.inverse i)
    codeRights := codeGrant
    codeValid := fun i => ?_
    permissions := child_scoped _ _
    wx := fun p ex wr => c.wx p ex.1 wr.1
    stackAvailable := ?_
    stackAligned := ?_
    inputAligned := ?_
    outputAligned := ?_
    inputValid := input.symm ▸ field_valid sourceFit .scratch 0
    outputValid := output.symm ▸ field_valid sourceFit .scratch 1
    incomingValid := incoming.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704 + 8 ≤ 2344)
    addValid := nestedConst.symm ▸ c.addValid
    negValid := nestedConst.symm ▸ c.negValid
    arithmeticValid := fun op => by rw [arithmetic_eq]; exact c.arithmeticValid true op
    arithmeticMatch := fun op => by
      rw [arithmetic_eq]
      exact (constant_limbs c ctx _ (c.arithmeticValid true op) (arith_fits op)
        (arith_read op)).trans (c.arithmeticMatch true op)
    arithmeticInverse := by
      rw [arithmetic_eq, ← c.arithmeticInverse true, byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro i
      apply ctx.constants
      refine .inl (.inr ⟨.multiply, ?_⟩)
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (c.arithmeticValid true .multiply) _ (by rw [arith_size]; omega)
    addMatch := by
      rw [nestedConst]
      exact (constant_limbs c ctx _ c.addValid (by change 48 ≤ 48; decide)
        (fun _ h => .inl (.inl (.inr (.inr (.inr (.inl h))))))).trans c.addMatch
    negMatch := by
      rw [nestedConst]
      exact (constant_limbs c ctx _ c.negValid (by change 48 ≤ 48; decide)
        (fun _ h => .inl (.inl (.inr (.inr (.inr (.inr h))))))).trans c.negMatch
    readOutput := fun p hit => by
      have grant := read_operand c (.scratch 1) p (output ▸ hit)
      exact ⟨grant.1, grant.2, .inr (.inl hit)⟩
    poolValid := nestedConst.symm ▸ c.poolValid
    exponentValid := nestedConst.symm ▸ c.exponentValid
    oneValid := nestedConst.symm ▸ c.oneValid
    poolAligned := nestedConst.symm ▸ c.poolAligned
    exponentAligned := nestedConst.symm ▸ c.exponentAligned
    inputOutput := by rw [input, output]; exact fields_disjoint sourceFit (.inr (by decide))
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
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    reduced := ?_ }
  · unfold BlsFp6Inverse.X86_64.Image.region
    rw [shape i]
    exact c.codeValid (.inverse i)
  · rw [childSP]
    have available := c.stackAvailable
    change 2344 ≤ (c.cpu.regs.get .rsp).toNat at available
    change 1704 ≤ (c.cpu.regs.get .rsp - 640#64).toNat
    omega
  · rw [childSP]
    have aligned := c.stackAligned
    change (c.cpu.regs.get .rsp - 640#64).toNat % 16 = 8
    omega
  · change (s.regs.get .rdi).toNat % 8 = 0
    rw [inverse_input entry]
    change (c.cpu.regs.get .rsp - 632#64 + 0#64).toNat % 8 = 0
    rw [BitVec.add_zero]
    have available := frame_base_end (c.cpu.regs.get .rsp) 632 (by have := c.stackAvailable; unfold stackBytes at *; omega)
    have aligned := c.stackAligned
    omega
  · change (s.regs.get .rsi).toNat % 8 = 0
    rw [inverse_output entry]
    change (c.cpu.regs.get .rsp - 632#64 + 288#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
    have available := frame_base_end (c.cpu.regs.get .rsp) 632 (by have := c.stackAvailable; unfold stackBytes at *; omega)
    have aligned := c.stackAligned
    have digit : (288#64 : Val).toNat = 288 := by decide
    rw [digit]
    omega
  · rw [input]
    exact fun p h => sourceFit.childApart .scratch p
      ⟨inverse_stack_in_child c entry p h.2, field_inside sourceFit .scratch 0 p h.1⟩
  · rw [output]
    exact fun p h => sourceFit.childApart .scratch p
      ⟨inverse_stack_in_child c entry p h.2, field_inside sourceFit .scratch 1 p h.1⟩
  · intro p exclusive shared
    rcases shared with ⟨i, code⟩ | fixed | link | src
    · exact c.separated p (rights p exclusive) (codeInside i p code)
    · exact c.separated p (rights p exclusive) (.inr (.inl (constIn p fixed)))
    · rcases exclusive with dst | stack
      · exact sourceFit.childApart .scratch p
          ⟨link_inside (c := c) entry p link, field_inside sourceFit .scratch 1 p (output ▸ dst)⟩
      · rw [child] at stack
        rw [incoming] at link
        exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
          (by decide : 0 + 1704 ≤ 1704) (by decide : 1704 + 8 ≤ 2344) p ⟨stack, link⟩
    · rw [input] at src
      rcases exclusive with dst | stack
      · rw [output] at dst
        exact fields_disjoint sourceFit (.inr (by decide : (1 : Fin 2) ≠ 0)) p ⟨dst, src⟩
      · exact sourceFit.childApart .scratch p
          ⟨inverse_stack_in_child c entry p stack, field_inside sourceFit .scratch 0 p src⟩
  · intro site _
    exact callee_base c entry site.1.operation
  · intro site held
    exact inverse_resume_valid c site held
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [entry.continuation, c.pc]
    exact c.canonicalLink (inverseSite, off) member
  · intro p hit
    have grant := c.readStack p (reads p hit)
    exact ⟨grant.1, grant.2, .inl (.inr (.inr (.inr hit)))⟩
  · intro p hit
    have grant := c.readStack p (inside p hit)
    exact ⟨grant.1, grant.2, .inr (.inr hit)⟩
  · intro p hit
    have grant := c.writeStack p (inside p hit)
    exact ⟨grant.1, grant.2, .inr hit⟩
  · intro p hit
    have grant := write_destination c (.scratch 1) p (output ▸ hit)
    exact ⟨grant.1, grant.2, .inl hit⟩
  · intro p hit
    have grant := c.readStack p (child_inside c p (link_inside (c := c) entry p hit))
    exact ⟨grant.1, grant.2, .inl (.inr (.inr (.inl hit)))⟩
  · intro p hit
    have grant := c.readConstants p (constIn p hit)
    exact ⟨grant.1, grant.2, .inl (.inr (.inl hit))⟩
  · rw [nestedConst]
    exact (congrArg BlsFpNeg.Words.value (constant_limbs c ctx exponent c.exponentValid (by change 48 ≤ 48; decide) expRead)).trans c.exponentMatch
  · rw [nestedConst]
    exact (congrArg BlsFpNeg.Words.value (constant_limbs c ctx one c.oneValid (by change 48 ≤ 48; decide) oneRead)).trans c.oneMatch
  · rw [nestedConst]
    exact (constant_limbs c ctx pool c.poolValid (by rw [pool_size]; decide) poolRead).trans c.poolMatch
  · rw [nestedConst, ← c.inverseMatch, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    apply ctx.constants _ ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by rw [show (BlsFp2Inverse.X86_64.pool hasADX sqBase).bytes = 56 from pool_size]; omega)
  · intro i
    have lanes := (decode_canonical _).mpr ready
    change BlsFp6Mul.reduced
      ((readLimbs s.mem (s.regs.get .rdi + BitVec.ofNat 64 (96 * i.val))).value,
       (readLimbs s.mem (s.regs.get .rdi + BitVec.ofNat 64 (96 * i.val) + 48#64)).value)
    rw [inverse_input entry]
    exact reduced_input _ _ i lanes

end Crypto.BlsFp12Inverse.X86_64
