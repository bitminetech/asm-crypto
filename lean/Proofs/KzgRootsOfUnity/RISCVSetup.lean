import Proofs.KzgRootsOfUnity.RISCVGenerateInvoke

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrInverse.RISCV64 (framed)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)

def exponentArea (s : CPU) : Region := regionSlice (stackArea s) 256 32
def savedArea (s : CPU) : Region := regionSlice (stackArea s) 320 104

structure Setup (base : Addr) (s out : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ 1200 ∧ LinkedReplay base s events out
  pc : out.pc = base + 0x88#64
  stack : out.reg 2#5 = locals s
  table : out.reg 9#5 = s.reg 10#5
  orderReg : out.reg 18#5 = BitVec.ofNat 64 order
  value : (readLimbs out.mem (locals s + 32#64)).value = encodeValue generator
  exponent : ∀ i : Fin 4, out.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (RootsOfUnity.exponent order)).word i.val
  saves : ∀ p, (savedArea s).Contains p → out.mem.cells p = (framed 64 s).mem.cells p
  trace : ∃ start, Prepared base s start order ∧
    LinkedReplay base s
      (preparationEvents base (s.reg 2#5) (Nat.log2 order) ++ generatorEvents start) out

private theorem stack_geometry {s t : CPU} (sp : t.reg 2#5 = locals s)
    (ptr : t.reg 10#5 = locals s + 32#64) :
    Crypto.Kzg.FrFromU64.RISCV64.stackRegion t = regionSlice (stackArea s) 32 224 ∧
    Crypto.Kzg.FrFromU64.RISCV64.outputRegion t = regionSlice (stackArea s) 288 32 := by
  constructor
  · change (⟨t.reg 2#5 - 224#64, 224⟩ : Region) = _
    rw [sp]
    exact generator_stack_slice s
  · change (⟨t.reg 10#5, 32⟩ : Region) = _
    rw [ptr]
    exact point_slice s

set_option maxHeartbeats 1200000 in
theorem setup {base : Addr} {s : CPU} {k : Nat} (c : Invocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) : ∃ t, Setup base s t (2 ^ k) := by
  obtain ⟨native, prepared⟩ := prepare_exponent c lower upper
  obtain ⟨invoked, cpuEq⟩ := generator_invocation c prepared
  obtain ⟨_, earlyBound, before, frontTrace⟩ := prepared.path
  have call := generate invoked (by rw [cpuEq]; exact prepared.seven)
    (by rw [cpuEq]; exact before.keeps_code c.code)
  rw [cpuEq] at call
  let t := Crypto.Kzg.FrFromU64.RISCV64.finished native
  obtain ⟨events, childBound, after, childTrace⟩ := call.path
  obtain ⟨childFrame, childOutput⟩ := stack_geometry prepared.stack prepared.dest
  refine ⟨t, ⟨_, by simp only [List.length_append]; omega, before.append after⟩, call.returns.trans prepared.link, call.stack.trans prepared.stack,
    (call.saved 2).trans prepared.output, (call.saved 3).trans prepared.orderReg, ?_, ?_, ?_, ?_⟩
  · rw [← prepared.dest]
    exact call.value
  · intro i
    have unchanged : t.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) =
        native.mem.read64 (locals s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have expValid : (exponentArea s).Valid := regionSlice_valid _ _ _ c.stack_valid
        (by change 256 + 32 ≤ 432; decide)
      have hit : (exponentArea s).Contains (locals s + BitVec.ofNat 64 (8 * i.val + j.val)) := by
        have position : locals s = (exponentArea s).base := congrArg Region.base (exponent_slice s)
        rw [position]
        apply caller_region_contains_offset _ expValid
        change 8 * i.val + j.val < 32
        have := i.isLt
        have := j.isLt
        omega
      apply call.frame
      · rw [childFrame]
        exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
          (by change 32 + 224 ≤ 256; decide) (by change 256 + 32 ≤ 432; decide) _ ⟨written, hit⟩
      · rw [childOutput]
        exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
          (by change 256 + 32 ≤ 288; decide) (by change 288 + 32 ≤ 432; decide) _ ⟨hit, written⟩
    exact unchanged.trans (prepared.exponentWords i)
  · intro p hit
    have same : t.mem.cells p = native.mem.cells p := by
      apply call.frame
      · rw [childFrame]
        exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
          (by change 32 + 224 ≤ 320; decide) (by change 320 + 104 ≤ 432; decide) p ⟨written, hit⟩
      · rw [childOutput]
        exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
          (by change 288 + 32 ≤ 320; decide) (by change 320 + 104 ≤ 432; decide) p ⟨written, hit⟩
    obtain ⟨words, stored⟩ := prepared.memory
    rw [same, stored, writeLimbs]
    apply writeWords_outside
    have actual := exponent_slice s
    exact caller_outside_delta (⟨locals s, 32⟩ : Region)
      (actual.symm ▸ regionSlice_valid _ _ _ c.stack_valid (by change 256 + 32 ≤ 432; decide)) p
      (fun wrote => regionSlices_disjoint _ _ _ _ _ c.stack_valid (by change 256 + 32 ≤ 320; decide)
        (by change 320 + 104 ≤ 432; decide) p ⟨actual ▸ wrote, hit⟩)
  · refine ⟨native, prepared, ?_⟩
    exact frontTrace ▸ childTrace ▸ before.append after

theorem setup_paired {base : Addr} {s t u v : CPU} {order : Nat}
    (a : Invocation base s order) (b : Invocation base t order)
    (left : Setup base s u order) (right : Setup base t v order) (sp : s.reg 2#5 = t.reg 2#5) :
    ∃ events : List (List Access), LinkedReplay base s events u ∧ LinkedReplay base t events v := by
  obtain ⟨sA, beforeA, traceA⟩ := left.trace
  obtain ⟨sB, beforeB, traceB⟩ := right.trace
  obtain ⟨innerA, aSame⟩ := generator_invocation a beforeA
  obtain ⟨innerB, bSame⟩ := generator_invocation b beforeB
  have slots : locals s = locals t := congrArg (· - 176#64) sp
  have shared : Crypto.Kzg.FrFromU64.RISCV64.SamePublic innerA innerB := by
    unfold Crypto.Kzg.FrFromU64.RISCV64.SamePublic
    rw [aSame, bSame]
    exact ⟨beforeA.stack.trans (slots.trans beforeB.stack.symm),
      beforeA.dest.trans ((congrArg (· + 32#64) slots).trans beforeB.dest.symm),
      beforeA.link.trans beforeB.link.symm⟩
  have same := generator_events_public shared
  rw [aSame, bSame] at same
  rw [← sp, ← same] at traceB
  exact ⟨_, traceA, traceB⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
