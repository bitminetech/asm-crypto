import Proofs.KzgBlobToPoly.RISCVParserReplay
import Proofs.KzgFrFromBytes.RISCVEqual

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64.Parser

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_write restricted_exec)
open Crypto.Kzg.FrFromBytes.RISCV64 (multiplyBase imageRegion stackRegion radixRegion inputRegion
  outputRegion constantRegion Result finished rejection)

abbrev ChildInvocation := Crypto.Kzg.FrFromBytes.RISCV64.Invocation
abbrev childScope := Crypto.Kzg.FrFromBytes.RISCV64.scope

structure Passing (base : Addr) (cpu : CPU) where
  pc : cpu.pc = base
  image : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, Crypto.Poly1305.RISCV64.loaded i.bytes (Crypto.Kzg.FrFromBytes.RISCV64.Image.address base i) cpu
  imageValid : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, (imageRegion base i).Valid
  executable : ∀ i : Crypto.Kzg.FrFromBytes.RISCV64.Image, cpu.mem.canExec (Crypto.Kzg.FrFromBytes.RISCV64.Image.address base i) (byteLength i.bytes + 2) = true
  codeAlign : base.toNat % 2 = 0
  multiplyAlign : (multiplyBase base).toNat % 2 = 0
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  outputAlign : (outputRegion cpu).base.toNat % 8 = 0
  constantAlign : (constantRegion base).base.toNat % 8 = 0
  stackRoom : 224 ≤ (cpu.reg 2#5).toNat
  stackValid : (stackRegion cpu).Valid
  inputValid : (inputRegion cpu).Valid
  radixValid : (radixRegion base).Valid
  outputValid : (outputRegion cpu).Valid
  constantValid : (constantRegion base).Valid
  stackInput : (stackRegion cpu).Disjoint (inputRegion cpu)
  outputInput : (outputRegion cpu).Disjoint (inputRegion cpu)
  stackRadix : (stackRegion cpu).Disjoint (radixRegion base)
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  scopeSeparated : ∀ p, (childScope base cpu).shared p → ¬(childScope base cpu).exclusive p
  readInput : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  readRadix : ∀ p, (radixRegion base).Contains p → cpu.mem.canRead p 1 = true
  readConstants : ∀ p, (constantRegion base).Contains p → cpu.mem.canRead p 1 = true
  readStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writeStack : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  writeOutput : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  radix : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  constants : readLimbs cpu.mem (constantRegion base).base = modulusWords
  inverse : cpu.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

private theorem byte_read {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.protected p) (granted : m.canRead p 1 = true) :
    (restrictMem scope m).canRead p 1 = true := by
  have all : ∀ i < 1, scope.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read all).trans granted

private theorem byte_write {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.exclusive p) (granted : m.canWrite p 1 = true) :
    (restrictMem scope m).canWrite p 1 = true := by
  have all : ∀ i < 1, scope.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write all).trans granted

theorem read_limbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
noncomputable def projected {base : Addr} {cpu : CPU} (h : Passing base cpu) : ChildInvocation base where
  cpu := view (childScope base cpu) cpu
  pc := h.pc
  imageValid := h.imageValid
  codeAlign := h.codeAlign
  multiplyAlign := h.multiplyAlign
  stackAlign := h.stackAlign
  returnAlign := h.returnAlign
  radixAlign := h.radixAlign
  outputAlign := h.outputAlign
  constantAlign := h.constantAlign
  stackRoom := h.stackRoom
  stackValid := h.stackValid
  inputValid := h.inputValid
  radixValid := h.radixValid
  outputValid := h.outputValid
  constantValid := h.constantValid
  stackInput := h.stackInput
  outputInput := h.outputInput
  stackRadix := h.stackRadix
  stackOutput := h.stackOutput
  scopeSeparated := h.scopeSeparated
  image := fun tag => by
    intro off present
    change UInt8.ofBitVec ((restrictMem (childScope base cpu) cpu.mem).read8 _) = _
    rw [restricted_read8]
    exact h.image tag off present
  executable := fun tag => by
    have held := fun off (hit : off < (imageRegion base tag).bytes) =>
      show (childScope base cpu).protected ((imageRegion base tag).base + BitVec.ofNat 64 off) from
        .inl (.inl ⟨tag, caller_region_contains_offset _ (h.imageValid tag) off hit⟩)
    exact (restricted_exec held).trans (h.executable tag)
  readInput := fun p hit => byte_read (.inl (.inr (.inr (.inr hit)))) (h.readInput p hit)
  readRadix := fun p hit => byte_read (.inl (.inr (.inr (.inl hit)))) (h.readRadix p hit)
  readConstants := fun p hit => byte_read (.inl (.inr (.inl hit))) (h.readConstants p hit)
  readStack := fun p hit => byte_read (.inr (.inr hit)) (h.readStack p hit)
  writeStack := fun p hit => byte_write (.inr hit) (h.writeStack p hit)
  writeOutput := fun p hit => byte_write (.inl hit) (h.writeOutput p hit)
  radix := by change (readLimbs (restrictMem _ cpu.mem) _).value = _; rw [read_limbs_view]; exact h.radix
  constants := by change readLimbs (restrictMem _ cpu.mem) _ = _; rw [read_limbs_view]; exact h.constants
  inverse := by change (restrictMem _ cpu.mem).read64 _ = _; rw [restricted_read64]; exact h.inverse
  permissionScope := restricted_scope _ _

open Crypto.Kzg.FrFromBytes.RISCV64 (stepBound rejectProgram)

inductive Trace {base : Addr} (c : ChildInvocation base) : List (List Access) → Prop where
  | accept {a b d} (valid : c.valid) (ran : Crypto.Kzg.FrFromBytes.RISCV64.Path c a b d) :
      Trace c (a ++ b ++ d)
  | reject {seen} (valid : ¬c.valid)
      (ran : Replay Crypto.Kzg.FrFromBytes.riscvInstructions base c.cpu rejectProgram seen (rejection c.cpu)) :
      Trace c seen

structure Execution {base : Addr} {s : CPU} (h : Passing (parserBase base) s)
    (events : List (List Access)) (out : CPU) : Prop where
  path : Path base s events out
  trace : Trace (projected h) events
  bounded : events.length ≤ stepBound
  result : Result (projected h) (view (childScope (parserBase base) s) out)
  frame : ∀ p, ¬(childScope (parserBase base) s).exclusive p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
theorem execute {base : Addr} {s : CPU} (h : Passing (parserBase base) s) :
    ∃ out events, Execution h events out := by
  let c := projected h
  let sc := childScope (parserBase base) s
  by_cases valid : c.valid
  · have ready := Crypto.Kzg.FrFromBytes.RISCV64.call_ready c valid
    obtain ⟨w, returned⟩ := ready.native_mul
    obtain ⟨a, b, d, child⟩ := Crypto.Kzg.FrFromBytes.RISCV64.accept_replay c valid ready w returned
    obtain ⟨early, first, earlyView, unchangedA⟩ := restore_replay (scope := sc) child.wrapper s rfl
    obtain ⟨mid, body, midView, unchangedB⟩ := restore_replay child.inner early earlyView
    obtain ⟨out, tail, lastView, unchangedD⟩ := restore_replay child.tail mid midView
    have path := ((Path.single (.child .parser) first).append (Path.single (.child .multiply) body)).append
      (Path.single (.child .parser) tail)
    have result := Crypto.Kzg.FrFromBytes.RISCV64.accept_result c valid ready child returned (BorrowAgreement.refl _ _)
    have budget : (a ++ b ++ d).length ≤ stepBound := by
      simp only [List.length_append, child.wrapper.event_count, child.inner.event_count, child.tail.event_count,
        stepBound, Nat.le_refl]
    exact ⟨out, _, path, .accept valid child, budget, lastView ▸ result,
      fun p away => (unchangedD p away).trans ((unchangedB p away).trans (unchangedA p away))⟩
  · obtain ⟨events, child⟩ := Crypto.Kzg.FrFromBytes.RISCV64.reject_replay c valid
    obtain ⟨out, replay, lastView, unchanged⟩ := restore_replay (scope := sc) child s rfl
    have result := Crypto.Kzg.FrFromBytes.RISCV64.reject_result c valid child (BorrowAgreement.refl _ _)
    have budget : events.length ≤ stepBound := by
      rw [child.event_count]
      decide +kernel
    exact ⟨out, _, Path.single (.child .parser) replay, .reject valid child, budget, lastView ▸ result, unchanged⟩

end Crypto.Kzg.BlobToPoly.RISCV64.Parser
