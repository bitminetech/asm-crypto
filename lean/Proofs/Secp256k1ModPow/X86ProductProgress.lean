import Proofs.Secp256k1ModPow.X86Copies
import Proofs.Secp256k1ModPow.X86ChildResult

namespace Crypto.Secp256k1.ModPow.X86_64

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

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView byteView_read)

private theorem copy_word (source : Mem) (src : Val) (i : Nat) (fits : i < 4) :
    source.readSize .q (src + BitVec.ofNat 64 (8 * i)) = outputWord (readLimbs source src) i := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases index with rfl | rfl | rfl | rfl
  · change source.readSize .q (src + 0#64) = source.readSize .q src
    rw [BitVec.add_zero]
  · rfl
  · rfl
  · rfl

private theorem same_words (m : Arm64.Memory) (p : Val) (left right : Nat → Val) (n : Nat)
    (same : ∀ i < n, left i = right i) : writeWords m p left n = writeWords m p right n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [writeWords, writeWords, ih (fun i hi => same i (by omega)), same n (by omega)]

attribute [local irreducible] writes in
theorem copied_limbs (m source : Mem) (p src : Val) :
    readLimbs (writes m p (fun i => source.readSize .q (src + BitVec.ofNat 64 (8 * i))) 4) p =
      readLimbs source src := by
  let values := fun i => source.readSize .q (src + BitVec.ofNat 64 (8 * i))
  have memory : byteView (writes m p values 4) =
      writeWords (byteView m) p (outputWord (readLimbs source src)) 4 :=
    (writes_byteView m p values 4).trans (same_words _ _ _ _ _ (copy_word source src))
  exact written_limbs (m := m) (out := writes m p values 4) p (readLimbs source src) memory

theorem four_writes_outside (m : Mem) (r : Region) (extent : r.Valid) (size : 32 ≤ r.bytes)
    (values : Nat → Val) (p : Val) (away : ¬r.Contains p) :
    (writes m r.base values 4).read p = m.read p := by
  have same := writeWords_outside (byteView m) r.base values 4 p
    (size.trans (caller_outside_delta r extent p away))
  rw [← writes_byteView] at same
  simpa only [byteView_read] using read8_of_cell p same

theorem LoopRegisters.square_slot {s t : Cpu} (p : LoopRegisters s t) : squareSlot t = squareSlot s := by
  rw [squareSlot, squareSlot, p.work_area]

theorem LoopRegisters.preserved {s t : Cpu} (regs : LoopRegisters s t) (g : RoundLayout s)
    (frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.read p = s.mem.read p) : StableInputs s t := by
  have inside (p : Val) (hit : (resultSlot s).Contains p) : (workArea s).Contains p :=
    regionSlice_inside _ 88 32 g.area (by change 120 ≤ 152; decide) p hit
  have tmp (p : Val) (hit : (squareSlot s).Contains p) : (workArea s).Contains p :=
    regionSlice_inside _ 120 32 g.area (by change 152 ≤ 152; decide) p hit
  have table (p : Val) (hit : (constantTable s).Contains p) : t.mem.read p = s.mem.read p :=
    frame p (fun h => g.separateTable p ⟨g.stack_in p h, hit⟩) (fun h => g.separateTable p ⟨inside p h, hit⟩) (fun h => g.separateTable p ⟨tmp p h, hit⟩)
  have exponent (p : Val) (hit : (publicExponent s).Contains p) : t.mem.read p = s.mem.read p :=
    frame p (fun h => g.separateExponent p ⟨g.stack_in p h, hit⟩) (fun h => g.separateExponent p ⟨inside p h, hit⟩) (fun h => g.separateExponent p ⟨tmp p h, hit⟩)
  have inputs (p : Val) (hit : (inputSlot s).Contains p) : t.mem.read p = s.mem.read p := by
    have awayStack := regionSlices_disjoint (workArea s) 0 56 56 32 g.area (by decide) (by change 88 ≤ 152; decide)
    have awayResult := regionSlices_disjoint (workArea s) 56 32 88 32 g.area (by decide) (by change 120 ≤ 152; decide)
    have tmpApart := regionSlices_disjoint (workArea s) 56 32 120 32 g.area (by decide) (by change 152 ≤ 152; decide)
    exact frame p (fun h => awayStack p ⟨h, hit⟩) (fun h => awayResult p ⟨hit, h⟩) (fun h => tmpApart p ⟨hit, h⟩)
  constructor
  · change (readLimbs t.mem (inputSlot t).base).value = _
    rw [regs.inputs, read_limbs_of_agreement _ _ _ g.input_valid (by change 32 ≤ 32; decide) inputs]
  · change (readLimbs t.mem (constantTable t).base).value = _
    rw [regs.table, read_limbs_of_agreement _ _ _ g.table (by change 32 ≤ 40; decide) table]
  · change (t.mem.readSize .q ((constantTable t).base + 32#64)).toNat = _
    rw [regs.table, read_word_of_agreement _ _ _ g.table table 32 (by change 40 ≤ 40; decide)]
  · change (readLimbs t.mem (publicExponent t).base).value = _
    rw [regs.exponent, read_limbs_of_agreement _ _ _ g.exponent (by change 32 ≤ 32; decide) exponent]

theorem RoundProduct.stable_inputs {site : ProductSite} {s t : Cpu}
    (step : RoundProduct site s t) (g : RoundLayout s) : StableInputs s t := by
  apply step.loop_registers.preserved g
  intro p stack acc tmp
  apply step.frame p stack
  cases site
  · exact tmp
  · exact acc

theorem RoundProduct.next_ready {s t : Cpu}
    (step : RoundProduct .multiply s t) (ready : RoundReady s) : RoundReady t := by
  let same := step.stable_inputs ready.layout
  refine ⟨step.loop_registers.layout ready.layout, ?_, ?_, ?_⟩
  · rw [same.modulus, same.inverse]; exact ready.modulus
  · rw [same.base, same.modulus]; exact ready.baseReduced
  · unfold accumulator
    rw [show resultSlot t = ProductSite.multiply.dstSlot t from rfl, step.value, same.modulus]
    exact bound_reference _ _ _ ready.modulus.positive

end Crypto.Secp256k1.ModPow.X86_64
