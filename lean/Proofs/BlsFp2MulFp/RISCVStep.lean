import Proofs.BlsFp2MulFp.RISCVLeaf

namespace Crypto.BlsFp2MulFp.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (align_link)
open Crypto.BlsFp2Mul (fieldRegion fieldValue FieldWrite)
open Crypto.BlsFp2MulFp.ARM64 (Destination Left Right)

def resultState (site : Site) (s : CPU) := runDecoded montgomeryCode (actualEntry site s)

def siteEvents (site : Site) (s : CPU) :=
  siteHeadEvents site s ++ observations montgomeryCode (actualEntry site s)

theorem resume_even (s : CPU) (site : Site) (even : s.pc.toNat % 2 = 0) :
    (resumeAddr site s).toNat % 2 = 0 := by
  have small : site.rvOffset + 4 < 2^64 := by cases site <;> decide
  have evenOff : (site.rvOffset + 4) % 2 = 0 := by cases site <;> decide
  simp only [resumeAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even, evenOff]

private theorem spill_only {base : Addr} (c : Invocation base) {curr : CPU} (site : Site)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Addr)
    (outside : ¬(layout c.cpu).spill.Contains p) :
    (backingMemory (actualEntry site curr)).cells p = curr.mem.cells p := by
  have foot := mul_footprints c site ready ptrs
  have region : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = (layout c.cpu).spill := by
    change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Crypto.Baseline.Region) = _
    rw [leaf_stack_base site ready ptrs]
    rfl
  refine (Crypto.Kzg.FrMul.RISCV64.save_outside _ foot.stack p ?_).trans ?_
  · rwa [region]
  · rw [ready.memory]

structure Stage {base : Addr} (c : Invocation base) (site : Site) (s t : CPU) where
  scalar : ScalarStep (layout c.cpu) site.index s.mem t.mem
  pointers : Pointers c.cpu t
  pc : t.pc = resumeAddr site c.cpu

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
theorem one_stage {base : Addr} (c : Invocation base) {curr : CPU} {past : List (List Access)}
    (prefixPath : Path c.cpu c.cpu past curr) (site : Site) (ptrs : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset site))
    (bounded : fieldValue curr.mem (layout c.cpu).scalar < modulus) :
    Path c.cpu curr (siteEvents site curr) (resultState site curr) ∧
      Nonempty (Stage c site curr (resultState site curr)) := by
  let entry := actualEntry site curr
  let out := resultState site curr
  obtain ⟨head, ready⟩ := enter_site site (prefixPath.keeps_placed c.placed) pc
  have through := prefixPath.append head
  have a := ready.left.trans (ptrs.left site)
  have b := ready.right.trans ptrs.scalar
  have d := ready.destination.trans (ptrs.destination site)
  obtain ⟨tail, ⟨scalar⟩, registers⟩ := run_leaf c site ptrs ready (through.keeps_placed c.placed)
    (through.keeps_permissions c.grants) (PoolReady.of_path c through)
    (by rw [ready.memory, b]; exact bounded)
  have store : ScalarStep (layout c.cpu) site.index curr.mem out.mem := by
    refine ⟨backingMemory entry, scalar.result, ?_, spill_only c site ready ptrs, ?_⟩
    · have memory : out.mem = writeWords (backingMemory entry) (entry.reg 10) scalar.result := scalar.memory
      change FieldWrite _ _ ((Destination site).base (layout c.cpu)) _
      rw [memory, d]
      exact FieldWrite.of_store _ _ _ (known_field c (Destination site))
    · have value := scalar.value
      rw [ready.memory, a, b] at value
      exact value
  have returned : out.pc = resumeAddr site c.cpu := by
    have raw : out.pc = entry.reg 1 &&& 18446744073709551614#64 := scalar.pc
    rw [raw, ready.link]
    exact align_link _ (resume_even _ site (c.placed.even .wrapper))
  exact ⟨head.append tail, ⟨⟨store, ⟨registers.out.trans (ready.outSaved.trans ptrs.output),
    registers.left.trans (ready.leftSaved.trans ptrs.input),
    registers.right.trans (ready.scalarSaved.trans ptrs.scalar), scalar.stack.trans (ready.stack.trans ptrs.stack)⟩,
    returned⟩⟩⟩

end Crypto.BlsFp2MulFp.RISCV64
