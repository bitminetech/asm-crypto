import Proofs.BlsFp2Inverse.RISCVPublic
import Proofs.BlsFp2Inverse.ARMMemoryFlow
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations run_keeps_register)
open Crypto.BlsFp2Inverse.ARM64 (MemoryStep valueAt)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (aligned_link)

def abiRegs : List Reg := [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def Kept (s t : CPU) : Prop := ∀ r ∈ abiRegs, t.reg r = s.reg r

theorem Kept.trans {a b c : CPU} (one : Kept a b) (two : Kept b c) : Kept a c :=
  fun r present => (two r present).trans (one r present)

theorem keeping_run {code : List Op} {s : CPU}
    (checked : ∀ r ∈ abiRegs, ∀ i ∈ code, i.registerTarget ≠ some r) : Kept s (runDecoded code s) :=
  fun r present => run_keeps_register _ _ r (checked r present)

theorem call_kept (site : Site) (s : CPU) : Kept s (entered site s) := by
  have certificate (site : Site) :
      ∀ r ∈ abiRegs, ∀ i ∈ arguments site ++ [call site], i.registerTarget ≠ some r := by
    cases site <;> decide +kernel
  have result := keeping_run (s := s) (certificate site)
  rw [Crypto.AES128CTR.RISCV64.run_append] at result
  exact result

structure Ready {base : Addr} (c : Invocation base) (site : Site) (s : CPU) : Prop where
  pointers : Pointers c.cpu s
  context : Context c s
  pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)

structure Stage {base : Addr} (c : Invocation base) (site : Site) (s t : CPU) : Prop where
  pointers : Pointers c.cpu t
  context : Context c t
  pc : t.pc = resume site base
  kept : Kept s t
  memory : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site s.mem t.mem

theorem Stage.next {base : Addr} {c : Invocation base} {site : Site} {s t : CPU}
    (stage : Stage c site s t) (next : Site) (offset : site.rvOffset + 4 = setupOffset next) :
    Ready c next t := ⟨stage.pointers, stage.context, by rw [stage.pc, resume, offset]⟩

theorem Stage.values {base : Addr} {c : Invocation base} {site : Site} {s t : CPU} (stage : Stage c site s t) :
    CallValues site (valueAt (layout c.cpu) s.mem) (valueAt (layout c.cpu) t.mem) :=
  ARM64.memory_step_values (valid_layout c)
    (fun slot track p h => nested_apart c slot track p h.symm) stage.memory

theorem Stage.canonical {base : Addr} {c : Invocation base} {site : Site} {s t : CPU} (stage : Stage c site s t) :
    valueAt (layout c.cpu) t.mem site.destination < modulus :=
  stage.values.value.symm ▸ value_canonical site _

theorem start_site {base : Addr} {c : Invocation base} {s : CPU} {site : Site} (ready : Ready c site s) :
    let trace := observations (arguments site ++ [call site]) s
    Native c s trace (entered site s) ∧ Context c (entered site s) ∧
      ChildRegisters site base c.cpu s (entered site s) := by
  have run := wrapper_call c ready.context.mapped site ready.pc
  exact ⟨.segment (i := .wrapper) ready.context wrapper_sail run,
    ready.context.advance run, child_registers site base ready.pointers ready.pc⟩

theorem resume_even {base : Addr} (c : Invocation base) (site : Site) :
    (resume site base).toNat % 2 = 0 :=
  even_offset base _ (c.alignedCode .wrapper) (by cases site <;> decide)

theorem finish_stage {base : Addr} {c : Invocation base} {s t : CPU} {site : Site}
    (before : Ready c site s) (ctx : Context c t)
    (regs : ChildRegisters site base c.cpu s (entered site s))
    (stack : t.reg 2 = (entered site s).reg 2)
    (ret : t.pc = (entered site s).reg 1 &&& ~~~(1#64))
    (kept : Kept (entered site s) t)
    (memory : MemoryStep (layout c.cpu) (nestedFrame c.cpu) site s.mem t.mem) : Stage c site s t := by
  have survive := (call_kept site s).trans kept
  refine ⟨⟨stack.trans regs.stack, (survive 18 (by decide)).trans before.pointers.input,
    (survive 9 (by decide)).trans before.pointers.output⟩, ctx, ?_, survive, memory⟩
  rw [ret, regs.link]
  exact aligned_link _ (resume_even c site)

theorem slot_shape (l : Layout) (slot : Slot) : fieldRegion (slot.area l).base = slot.area l := by
  cases slot <;> rfl

theorem field_step {base : Addr} {c : Invocation base} {s t : CPU} {site : Site}
    {backing : Arm64.Memory} {answer : Words}
    (stored : FieldWrite backing t.mem (site.destination.area (layout c.cpu)).base answer)
    (value : answer.value = site.value (valueAt (layout c.cpu) s.mem))
    (apart : ∀ p, ¬(nestedFrame c.cpu).Contains p → backing.cells p = s.mem.cells p) :
    MemoryStep (layout c.cpu) (nestedFrame c.cpu) site s.mem t.mem := by
  refine ⟨(congrArg Words.value stored.result).trans value, ?_⟩
  intro p out spill
  exact (stored.outside p (fun h => out (slot_shape _ _ ▸ h))).trans (apart p spill)

theorem slot_value {l : Layout} {m : Arm64.Memory} (slot : Slot) (track : slot.tracked) :
    (readLimbs m (slot.area l).base).value = valueAt l m slot := by
  rw [valueAt, if_pos track]
  rfl

end Crypto.BlsFp2Inverse.RISCV64
