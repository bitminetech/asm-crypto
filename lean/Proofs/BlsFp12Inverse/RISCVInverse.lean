import Proofs.BlsFp12Inverse.RISCVDispatch
import Proofs.BlsFp6Inverse.RISCVPaired

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFpPow.RISCV64 (Window ReadSame)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (decode_canonical)

def inverseSite : Site := ⟨.scratch 1, .inverse (.scratch 0)⟩

theorem inverse_input {origin s : CPU} {off : Nat} (entry : Entered origin s inverseSite off) :
    s.reg 10#5 = (layout origin).address .scratch 0 :=
  entry.argument0 (.source (.scratch 0)) rfl

theorem inverse_output {origin s : CPU} {off : Nat} (entry : Entered origin s inverseSite off) :
    s.reg 11#5 = (layout origin).address .scratch 1 :=
  entry.argument1 (.target (.scratch 1)) rfl

theorem inverse_frame {origin s : CPU} {off : Nat} (entry : Entered origin s inverseSite off) :
    BlsFp6Inverse.RISCV64.frame s = (layout origin).child := by
  rw [child_stack]
  change (⟨s.reg 2#5 - 1840#64, 1840⟩ : Region) = _
  rw [entry.pointers.work]

private theorem nested_pc {a b : CPU} (same : a.pc = b.pc) (delta : Int) :
    (BlsFp6Inverse.RISCV64.anchor a delta).pc = (BlsFp6Inverse.RISCV64.anchor b delta).pc :=
  congrArg (fun p => p + BitVec.ofInt 64 delta) same

private theorem multiply_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2Mul.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2Mul.RISCV64.Image.addr, same]

private theorem add_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2Add.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2Add.RISCV64.Image.addr, BlsFp2Add.RISCV64.calleeAddr, same]

private theorem subtract_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2Sub.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2Sub.RISCV64.Image.addr, BlsFp2Sub.RISCV64.calleeAddr, same]

private theorem nonresidue_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2MulNr.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2MulNr.RISCV64.Image.addr, same]

private theorem square_pc {a b : CPU} (same : a.pc = b.pc) (image : BlsFp2Square.RISCV64.Image) :
    image.addr a = image.addr b := by
  cases image <;> simp only [BlsFp2Square.RISCV64.Image.addr, same]

theorem inverse_image {origin s : CPU} {off : Nat} (entry : Entered origin s inverseSite off)
    (i : BlsFp6Inverse.RISCV64.Image) :
    i.address s = (Image.inverse i).address origin := by
  have pc : s.pc = (nested origin).pc := entry.pc
  cases i with
  | wrapper => exact pc
  | multiply i => exact multiply_pc (nested_pc pc _) i
  | add i => exact add_pc (nested_pc pc _) i
  | subtract i => exact subtract_pc (nested_pc pc _) i
  | nonresidue i => exact nonresidue_pc (nested_pc pc _) i
  | square i => exact square_pc (nested_pc pc _) i
  | inverse i =>
    exact congrArg (fun addr => BlsFp2Inverse.RISCV64.codeBase addr i)
      (nested_pc pc BlsFp6Inverse.riscvInverseDelta)

theorem inverse_constants_eq {origin s : CPU} {off : Nat}
    (entry : Entered origin s inverseSite off) :
    BlsFp6Inverse.RISCV64.inverseBase s = BlsFp6Inverse.RISCV64.inverseBase (nested origin) := by
  have pc : s.pc = (nested origin).pc := entry.pc
  exact congrArg (fun p => p + BitVec.ofInt 64 BlsFp6Inverse.riscvInverseDelta) pc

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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
noncomputable def inverse_invocation {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s)
    (even : off % 2 = 0) (canonical : (coefficients (layout c.cpu) s.mem .scratch 0).canonical) :
    BlsFp6Inverse.RISCV64.Invocation (inverseBase c.cpu) := by
  let l := layout c.cpu
  let next := nested c.cpu
  have input : BlsFp6Inverse.RISCV64.inputArea s = l.field .scratch 0 := by
    change (⟨s.reg 10#5, 288⟩ : Region) = _
    rw [inverse_input entry]
    rfl
  have output : BlsFp6Inverse.RISCV64.outputArea s = l.field .scratch 1 := by
    change (⟨s.reg 11#5, 288⟩ : Region) = _
    rw [inverse_output entry]
    rfl
  have child := inverse_frame entry
  have place := inverse_image entry
  have parentScope (p : Addr) (h : (BlsFp6Inverse.RISCV64.scope s).exclusive p) :
      (scope c.cpu).exclusive p :=
    h.elim (fun dst => output_exclusive c (.scratch 1) p (output ▸ dst))
      (fun stack => .inr (child_inside c p (child ▸ stack)))
  have const_eq := inverse_constants_eq entry
  have constants_at (p : Addr) (h : BlsFp6Inverse.RISCV64.constants s p) :
      constants c.cpu p := by
    apply Or.inl
    unfold BlsFp6Inverse.RISCV64.constants at *
    rwa [const_eq] at h
  have pool : ReadSame s.mem c.cpu.mem (BlsFp2Inverse.RISCV64.poolArea
      (BlsFp6Inverse.RISCV64.inverseBase next)) := fun p h => ctx.constant p (.inl (.inr (.inr h)))
  have exponent : ReadSame s.mem c.cpu.mem (BlsFp2Inverse.RISCV64.exponentArea
      (BlsFp6Inverse.RISCV64.inverseBase next)) := fun p h => ctx.constant p (.inl (.inl h))
  have one : ReadSame s.mem c.cpu.mem (BlsFp2Inverse.RISCV64.oneArea
      (BlsFp6Inverse.RISCV64.inverseBase next)) := fun p h => ctx.constant p (.inl (.inr (.inl h)))
  have endpoint := frame_base_end (c.cpu.reg 2) 688 (by have := c.stackAvailable; unfold stackBytes at *; omega)
  have valid := valid_layout c
  refine {
    cpu := s
    pc := entry.pc
    mapped := ⟨fun i => place i ▸ ctx.mapped.code (.inverse i),
      fun i => place i ▸ ctx.mapped.exec (.inverse i),
      fun i => place i ▸ ctx.mapped.aligned (.inverse i)⟩
    placement := fun i => place i ▸ ctx.placement (.inverse i)
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := input.symm ▸ field_window c .scratch 0
    output := output.symm ▸ field_window c .scratch 1
    exponent := const_eq.symm ▸ c.exponent
    pool := const_eq.symm ▸ c.pool
    one := const_eq.symm ▸ c.one
    inputOutput := by rw [input, output]; exact fields_disjoint valid (.inr (by decide))
    inputStack := ?_
    outputStack := ?_
    separated := ?_
    readInput := fun p h => ctx.canRead p (c.readStack p
      (work_inside c p (field_inside valid .scratch 0 p (input ▸ h))))
    writeOutput := fun p h => ctx.canWrite p (c.writeStack p
      (work_inside c p (field_inside valid .scratch 1 p (output ▸ h))))
    readStack := fun p h => ctx.canRead p (c.readStack p (child_inside c p (child ▸ h)))
    writeStack := fun p h => ctx.canWrite p (c.writeStack p (child_inside c p (child ▸ h)))
    readConstants := fun p h => ctx.canRead p (c.readConstants p (constants_at p h))
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_
    ambient := scope c.cpu
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p h w => c.separated p w (.inr (.inl (constants_at p h)))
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
    change (c.cpu.reg 2 - 688#64).toNat % 16 = 0
    omega
  · change 1840 ≤ (s.reg 2#5).toNat
    rw [entry.pointers.work]
    have enough := c.stackAvailable
    change 2528 ≤ (c.cpu.reg 2).toNat at enough
    change 1840 ≤ (c.cpu.reg 2 - 688#64).toNat
    omega
  · rw [child]
    exact c.stackRAM.prefix (by decide)
  · rw [input, child]
    exact fun p hit => valid.childApart .scratch p ⟨hit.2, field_inside valid .scratch 0 p hit.1⟩
  · rw [output, child]
    exact fun p hit => valid.childApart .scratch p ⟨hit.2, field_inside valid .scratch 1 p hit.1⟩
  · intro p exclusive shared
    rcases shared with ⟨i, code⟩ | cons | src
    · exact c.separated p (parentScope p exclusive) (.inl ⟨.inverse i, by
        unfold BlsFp6Inverse.RISCV64.Image.region at code
        change (⟨(Image.inverse i).address c.cpu, _⟩ : Region).Contains p
        rwa [← place]⟩)
    · exact c.separated p (parentScope p exclusive) (.inr (.inl (constants_at p cons)))
    · rw [input] at src
      rcases exclusive with dst | stack
      · rw [output] at dst
        exact fields_disjoint valid (.inr (by decide : (1 : Fin 2) ≠ 0)) p ⟨dst, src⟩
      · exact valid.childApart .scratch p ⟨child ▸ stack, field_inside valid .scratch 0 p src⟩
  · rw [const_eq]
    exact (congrArg BlsFpNeg.Words.value (exponent.limbs c.exponent.extent (by decide : 48 ≤ 48))).trans c.exponentMatch
  · rw [const_eq]
    exact (congrArg BlsFpNeg.Words.value (one.limbs c.one.extent (by decide : 48 ≤ 48))).trans c.oneMatch
  · rw [const_eq]
    exact (pool.limbs c.pool.extent (by decide : 48 ≤ 56)).trans c.poolMatch
  · rw [const_eq]
    exact (pool.word c.pool.extent 48 (by decide : 48 + 8 ≤ 56)).trans c.inverseMatch
  · intro i
    have limbs := (decode_canonical _).mpr canonical
    change BlsFp6Mul.reduced
      ((BlsFpMul.RISCV64.readLimbs s.mem (s.reg 10#5 + BitVec.ofNat 64 (96 * i.val))).value,
       (BlsFpMul.RISCV64.readLimbs s.mem (s.reg 10#5 + BitVec.ofNat 64 (96 * i.val) + 48#64)).value)
    rw [inverse_input entry]
    exact reduced_input _ _ i limbs
  · intro p h
    rcases h with shared | exclusive
    · rcases shared with ⟨i, code⟩ | fixed | src
      · exact .inl (.inl ⟨.inverse i, by
          unfold BlsFp6Inverse.RISCV64.Image.region at code
          change (⟨(Image.inverse i).address c.cpu, _⟩ : Region).Contains p
          rwa [← place]⟩)
      · exact .inl (.inr (.inl (constants_at p fixed)))
      · exact .inr (.inr (work_inside c p (field_inside valid .scratch 0 p (input ▸ src))))
    · exact .inr (parentScope p exclusive)

theorem inverse_cpu {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s)
    (even : off % 2 = 0) (canonical : (coefficients (layout c.cpu) s.mem .scratch 0).canonical) :
    (inverse_invocation c entry ctx even canonical).cpu = s := rfl

end Crypto.BlsFp12Inverse.RISCV64
