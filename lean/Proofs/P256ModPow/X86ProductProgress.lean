import Proofs.P256ModPow.X86ChildResult

namespace Crypto.P256.ModPow.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModAdd (Words)

structure StableInputs (s out : Cpu) : Prop where
  base : multiplicand out = multiplicand s
  modulus : tableModulus out = tableModulus s
  inverse : tableInverse out = tableInverse s
  exponent : exponentValue out = exponentValue s

structure LoopRegisters (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  outptr : t.regs.get .rbx = s.regs.get .rbx
  expPtr : t.regs.get .rbp = s.regs.get .rbp
  tablePtr : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = s.regs.get .r13

theorem LoopRegisters.trans {s t u : Cpu} (a : LoopRegisters s t) (b : LoopRegisters t u) : LoopRegisters s u :=
  ⟨b.stack.trans a.stack, b.outptr.trans a.outptr, b.expPtr.trans a.expPtr,
    b.tablePtr.trans a.tablePtr, b.index.trans a.index⟩

theorem RoundProduct.loop_registers {site : ProductSite} {s t : Cpu}
    (out : RoundProduct site s t) : LoopRegisters s t :=
  ⟨out.stack, out.saved 0, out.saved 1, out.saved 2, out.saved 3⟩

theorem LoopRegisters.work_area {s t : Cpu} (same : LoopRegisters s t) : workArea t = workArea s := by
  rw [workArea, workArea, same.stack]

theorem LoopRegisters.inputs {s t : Cpu} (same : LoopRegisters s t) : inputSlot t = inputSlot s := by
  rw [inputSlot, inputSlot, same.work_area]

theorem LoopRegisters.result {s t : Cpu} (same : LoopRegisters s t) : resultSlot t = resultSlot s := by
  rw [resultSlot, resultSlot, same.work_area]

theorem LoopRegisters.table {s t : Cpu} (same : LoopRegisters s t) : constantTable t = constantTable s := by
  rw [constantTable, constantTable, same.tablePtr]

theorem LoopRegisters.exponent {s t : Cpu} (same : LoopRegisters s t) : publicExponent t = publicExponent s := by
  rw [publicExponent, publicExponent, same.expPtr]

theorem LoopRegisters.layout {s t : Cpu} (same : LoopRegisters s t) (g : RoundLayout s) : RoundLayout t := by
  constructor
  · rw [same.work_area]; exact g.area
  · rw [same.exponent]; exact g.exponent
  · rw [same.table]; exact g.table
  · rw [same.work_area, same.exponent]; exact g.separateExponent
  · rw [same.work_area, same.table]; exact g.separateTable

theorem LoopRegisters.unchanged {s t : Cpu} (same : LoopRegisters s t) (mem : t.mem = s.mem) : StableInputs s t := by
  constructor
  · simp only [multiplicand, mem, same.inputs]
  · simp only [tableModulus, mem, same.table]
  · simp only [tableInverse, mem, same.table]
  · simp only [exponentValue, mem, same.exponent]

theorem LoopRegisters.same_ready {s t : Cpu} (same : LoopRegisters s t) (mem : t.mem = s.mem)
    (old : RoundReady s) : RoundReady t := by
  have values := same.unchanged mem
  have acc : accumulator t = accumulator s := by simp only [accumulator, mem, same.result]
  refine ⟨same.layout old.layout, ?_, ?_, ?_⟩
  · rw [values.modulus, values.inverse]; exact old.modulus
  · rw [values.base, values.modulus]; exact old.baseReduced
  · rw [acc, values.modulus]; exact old.productReduced

theorem RoundProduct.stable_inputs {site : ProductSite} {s t : Cpu}
    (step : RoundProduct site s t) (g : RoundLayout s) : StableInputs s t := by
  let regs := step.loop_registers
  have inside (p : Val) (hit : (resultSlot s).Contains p) : (workArea s).Contains p :=
    regionSlice_inside _ 88 32 g.area (by change 120 ≤ 120; decide) p hit
  have table (p : Val) (hit : (constantTable s).Contains p) : t.mem.read p = s.mem.read p :=
    step.frame p (fun h => g.separateTable p ⟨g.stack_in p h, hit⟩) (fun h => g.separateTable p ⟨inside p h, hit⟩)
  have exponent (p : Val) (hit : (publicExponent s).Contains p) : t.mem.read p = s.mem.read p :=
    step.frame p (fun h => g.separateExponent p ⟨g.stack_in p h, hit⟩) (fun h => g.separateExponent p ⟨inside p h, hit⟩)
  have inputs (p : Val) (hit : (inputSlot s).Contains p) : t.mem.read p = s.mem.read p := by
    have awayStack := regionSlices_disjoint (workArea s) 0 56 56 32 g.area (by decide) (by change 88 ≤ 120; decide)
    have awayResult := regionSlices_disjoint (workArea s) 56 32 88 32 g.area (by decide) (by change 120 ≤ 120; decide)
    exact step.frame p (fun h => awayStack p ⟨h, hit⟩) (fun h => awayResult p ⟨hit, h⟩)
  constructor
  · change (readLimbs t.mem (inputSlot t).base).value = _
    rw [regs.inputs, read_limbs_of_agreement _ _ _ g.input_valid (by change 32 ≤ 32; decide) inputs]
  · change (readLimbs t.mem (constantTable t).base).value = _
    rw [regs.table, read_limbs_of_agreement _ _ _ g.table (by change 32 ≤ 40; decide) table]
  · change (t.mem.readSize .q ((constantTable t).base + 32#64)).toNat = _
    rw [regs.table, read_word_of_agreement _ _ _ g.table table 32 (by change 40 ≤ 40; decide)]
  · change (readLimbs t.mem (publicExponent t).base).value = _
    rw [regs.exponent, read_limbs_of_agreement _ _ _ g.exponent (by change 32 ≤ 32; decide) exponent]

theorem RoundProduct.next_ready {site : ProductSite} {s t : Cpu}
    (step : RoundProduct site s t) (ready : RoundReady s) : RoundReady t := by
  let same := step.stable_inputs ready.layout
  refine ⟨step.loop_registers.layout ready.layout, ?_, ?_, ?_⟩
  · rw [same.modulus, same.inverse]; exact ready.modulus
  · rw [same.base, same.modulus]; exact ready.baseReduced
  · rw [step.value, same.modulus]
    exact bound_reference _ _ _ ready.modulus.positive

end Crypto.P256.ModPow.X86_64
