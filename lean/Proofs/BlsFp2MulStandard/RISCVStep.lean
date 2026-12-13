import Proofs.BlsFp2MulStandard.RISCVLeaf

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (align_link)
open Crypto.BlsFp2Mul (fieldRegion fieldValue FieldWrite)

def resultState (site : Site) (s : CPU) := runDecoded (leafCode site.op) (actualEntry site s)

def siteEvents (site : Site) (s : CPU) :=
  siteHeadEvents site s ++ observations (leafCode site.op) (actualEntry site s)

theorem resume_even (s : CPU) (site : Site) (even : s.pc.toNat % 2 = 0) :
    (resumeAddr site s).toNat % 2 = 0 := by
  have small : site.rvOffset + 4 < 2^64 := by cases site <;> decide
  have evenOff : (site.rvOffset + 4) % 2 = 0 := by cases site <;> decide
  simp only [resumeAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even, evenOff]

private theorem spill_only {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Addr)
    (outside : ¬(childSpill c.cpu).Contains p) :
    (backingMemory site.op (actualEntry site curr)).cells p = curr.mem.cells p := by
  cases op : site.op
  · change (actualEntry site curr).mem.cells p = _
    rw [ready.memory]
  · change (actualEntry site curr).mem.cells p = _
    rw [ready.memory]
  · have foot := mul_footprints c site op ready ptrs
    have region : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = (childSpill c.cpu) := by
      change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Crypto.Baseline.Region) = _
      rw [leaf_stack_base site ready ptrs]
      rfl
    refine (Crypto.Kzg.FrMul.RISCV64.save_outside _ foot.stack p ?_).trans ?_
    · rwa [region]
    · rw [ready.memory]

structure Stage {base : Addr} (c : Invocation base) (site : Site) (s t : CPU) where
  status : t.reg 10 = 0
  scalar : ScalarStep site (layout c.cpu) (childSpill c.cpu) s.mem t.mem
  pointers : Pointers c.cpu t
  pc : t.pc = resumeAddr site c.cpu
  untouched : ∀ r, Untouched r → t.reg r = s.reg r

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem one_stage {base : Addr} (c : Invocation base) {curr : CPU} {past : List (List Access)}
    (prefixPath : Path c.cpu c.cpu past curr) (site : Site) (ptrs : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset site))
    (boundedA : memoryValues (layout c.cpu) curr.mem site.arguments.left < modulus)
    (boundedB : memoryValues (layout c.cpu) curr.mem site.arguments.right < modulus) :
    Path c.cpu curr (siteEvents site curr) (resultState site curr) ∧
      Nonempty (Stage c site curr (resultState site curr)) := by
  let entry := actualEntry site curr
  let out := resultState site curr
  obtain ⟨head, ready⟩ := enter_site site (prefixPath.keeps_placed c.placed) pc
  have through := prefixPath.append head
  have a := ready.left.trans (ptrs.resolve _)
  have b := ready.right.trans (ptrs.resolve _)
  have d := ready.destination.trans (ptrs.resolve _)
  obtain ⟨tail, ⟨scalar⟩, registers⟩ := run_leaf c site ptrs ready (through.keeps_placed c.placed)
    (through.keeps_permissions c.grants) (PoolReady.of_path c through)
    (by rw [ready.memory, a]; exact boundedA) (by rw [ready.memory, b]; exact boundedB)
  have store : ScalarStep site (layout c.cpu) (childSpill c.cpu) curr.mem out.mem := by
    refine ⟨backingMemory site.op entry, scalar.result, ?_, spill_only c site ready ptrs, ?_⟩
    · have memory : out.mem = writeWords (backingMemory site.op entry) (entry.reg 12) scalar.result := scalar.memory
      rw [memory, d]
      exact FieldWrite.of_store _ _ _ (result_field c site)
    · have value := scalar.value
      rw [ready.memory, a, b] at value
      exact value
  have returned : out.pc = resumeAddr site c.cpu := by
    have raw : out.pc = entry.reg 1 &&& 18446744073709551614#64 := scalar.pc
    rw [raw, ready.link]
    exact align_link _ (resume_even _ site (c.placed.even .wrapper))
  refine ⟨head.append tail, ⟨⟨scalar.status, store, ⟨registers.out.trans (ready.outSaved.trans ptrs.output),
    registers.left.trans (ready.leftSaved.trans ptrs.left),
    registers.right.trans (ready.rightSaved.trans ptrs.right), scalar.stack.trans (ready.stack.trans ptrs.scratch)⟩,
    returned, ?_⟩⟩⟩
  intro r hr
  refine (registers.untouched r hr).trans ((call_register site _ r ?_).trans ?_)
  · simp [Untouched] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · change (runDecoded (arguments site) curr).reg r = _
    simp [Untouched] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases site <;> apply Crypto.AES128CTR.RISCV64.run_keeps_register <;> decide +kernel

end Crypto.BlsFp2MulStandard.RISCV64
