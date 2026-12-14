import Proofs.Secp256k1ModPow.X86Iteration
import Proofs.P256ModPow.WordBits

open Crypto.P256.ModPow (round limbAt exponent_bit referenceValue round_correct next_index)

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (readLimbs)

theorem bit_taken_eq (s : Cpu) (i : Fin 256) (index : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    bitTaken s = (exponentValue s).testBit i.val := by
  have width : i.val < 2 ^ 64 := by have := i.isLt; omega
  have limb : s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8 * (i.val / 64))) =
      limbAt (readLimbs s.mem (s.regs.get .rbp)) (i.val / 64) := by
    have fits : i.val / 64 ≤ 3 := by have := i.isLt; omega
    interval_cases k : i.val / 64 <;> simp [readLimbs, limbAt, k]
  rw [bitTaken, index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, limb]
  exact exponent_bit _ i

structure SimpleFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  destination : t.regs.get .rbx = s.regs.get .rbx
  exponentPtr : t.regs.get .rbp = s.regs.get .rbp
  tablePtr : t.regs.get .r12 = s.regs.get .r12
  memory : t.mem = s.mem

theorem SimpleFrame.preserves {s t : Cpu} (frame : SimpleFrame s t) (r : RoundReady s) :
    RoundReady t ∧ StableInputs s t ∧ accumulator t = accumulator s := by
  have area : workArea t = workArea s := by rw [workArea, workArea, frame.stack]
  have a : resultSlot t = resultSlot s := by rw [resultSlot, resultSlot, area]
  have b : inputSlot t = inputSlot s := by rw [inputSlot, inputSlot, area]
  have m : constantTable t = constantTable s := by rw [constantTable, constantTable, frame.tablePtr]
  have e : publicExponent t = publicExponent s := by rw [publicExponent, publicExponent, frame.exponentPtr]
  have same : StableInputs s t := by
    constructor <;>
      simp only [multiplicand, tableModulus, tableInverse, exponentValue, frame.memory, a, b, m, e]
  have acc : accumulator t = accumulator s := by simp only [accumulator, frame.memory, a]
  have geo : RoundLayout t := by
    constructor
    · rw [area]; exact r.layout.area
    · rw [e]; exact r.layout.exponent
    · rw [m]; exact r.layout.table
    · rw [area, e]; exact r.layout.separateExponent
    · rw [area, m]; exact r.layout.separateTable
  refine ⟨⟨geo, ?_, ?_, ?_⟩, same, acc⟩
  · rw [same.modulus, same.inverse]; exact r.modulus
  · rw [same.base, same.modulus]; exact r.baseReduced
  · rw [acc, same.modulus]; exact r.productReduced

structure CompletedCycle (s t : Cpu) (i : Fin 256) : Prop where
  pc : t.rip = if 0 < i.val then s.rip else s.rip + 111#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  exponent : t.regs.get .rbp = s.regs.get .rbp
  table : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = BitVec.ofNat 64 i.val - 1#64
  ready : RoundReady t
  base : multiplicand t = multiplicand s
  modulus : tableModulus t = tableModulus s
  bits : exponentValue t = exponentValue s
  value : accumulator t = round (tableModulus s) (multiplicand s) (exponentValue s) i.val (accumulator s)
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
theorem cycle_effect {base : Val} (h : RoundCode base) (s : Cpu) (i : Fin 256)
    (pc : s.rip = base + 103#64) (live : s.ms = none) (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : CompletedCycle s (cycle s) i := by
  let finished := products s
  let next := cycle s
  obtain ⟨done, value⟩ := products_effect h s i pc live counter ready
  have origin : finished.rip - 106#64 = s.rip := by
    rw [show finished.rip = s.rip + 106#64 from done.pc, BitVec.add_sub_cancel]
  have target : canonical (finished.rip - 106#64) = true := by
    rw [origin, pc]
    exact h.wrapper 103 (by decide +kernel)
  obtain ⟨branch, alive, mem, idx, regs⟩ :=
    latch_effect finished i done.live (done.kept.index.trans counter) target
  have bounds : SimpleFrame finished next :=
    ⟨regs _ (by decide : GPR.r13 ≠ .rsp), regs _ (by decide : GPR.r13 ≠ .rbx),
      regs _ (by decide : GPR.r13 ≠ .rbp), regs _ (by decide : GPR.r13 ≠ .r12), mem⟩
  obtain ⟨nextReady, kept, acc⟩ := bounds.preserves done.ready
  have square := ProductSite.square.product_effect (ProductSite.square.child_entry s base live pc h.multiply) ready
    (h.return_site .square pc)
  have squareBit : bitTaken (savedSquare (ProductSite.square.out s)) = (exponentValue s).testBit i.val := by
    rw [bit_taken_eq _ i ((square.completed ready).loop_registers.index.trans counter), (square.completed ready).inputs.exponent]
  refine ⟨?_, alive, bounds.stack.trans done.kept.stack, bounds.destination.trans done.kept.outptr,
    bounds.exponentPtr.trans done.kept.expPtr, bounds.tablePtr.trans done.kept.tablePtr,
    idx.trans (congrArg (fun c => c - 1#64) (done.kept.index.trans counter)), nextReady,
    kept.base.trans done.base, kept.modulus.trans done.table, kept.exponent.trans done.exponent, ?_, ?_⟩
  · change next.rip = _
    rw [show next.rip = _ from branch, origin, show finished.rip = _ from done.pc, BitVec.add_assoc]
    rfl
  · rw [acc, value, squareBit]
    rfl
  · intro p stack out tmp
    rw [bounds.memory]
    exact done.frame p stack out tmp

end Crypto.Secp256k1.ModPow.X86_64
