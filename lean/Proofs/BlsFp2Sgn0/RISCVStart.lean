import Proofs.BlsFp2Sgn0.RISCVComponentRun
import Proofs.BlsFp2Sgn0.RISCVParentMemory
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFp2Sgn0.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access reg_put)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (DataGrants dataGrants_append fragment_replay Op)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.BlsFpCanonical.RISCV64 (saved phase_grants saveStores reserve reserve_stack reserve_effect framed frameBase)
open Crypto.Kzg.FrCanonical.RISCV64 (write_window)

variable {base : Addr} (c : Invocation base)

def outerFrame (s : CPU) := regionSlice (stackRegion s) 240 160

theorem outer_location (s : CPU) : (outerFrame s).base = frameBase s := by
  simpa [outerFrame, scratch, frameBase] using scratch_location s

theorem outer_aligned : (outerFrame c.cpu).base.toNat % 8 = 0 := by
  rw [outer_location, frameBase, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  have aligned := c.stackAlign
  change (2 ^ 64 - 160 + (c.cpu.reg 2#5).toNat) % 8 = 0
  omega

theorem outer_valid : (outerFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 240 + 160 ≤ 400)

theorem outer_inside (p : Addr) (held : (outerFrame c.cpu).Contains p) : (stackRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by decide : 240 + 160 ≤ 400) p held

theorem first_grants : DataGrants firstTransfer c.cpu := by
  have windows : SizedWindows 160 [] [2#5] (reserve c.cpu) := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned fits
    obtain rfl := List.mem_singleton.mp member
    rw [reserve_stack, ← outer_location]
    exact write_window c.cpu (outerFrame c.cpu) (outer_valid c) (outer_aligned c)
      (fun p held => c.writeStack p (outer_inside c p held)) off aligned fits
  have storesValid := phase_grants (ops := saveStores saved.zipIdx) windows (by decide +kernel)
  have split : firstTransfer = [Crypto.X25519.Add.RISCV64.scalar (.addi 2 2 (-160#64)) 2] ++
      (saveStores saved.zipIdx ++ coreOps (firstArgs ++ [firstCall])) := rfl
  have initial : Crypto.Poly1305.RISCV64.execute
      [Crypto.X25519.Add.RISCV64.scalar (.addi 2 2 (-160#64)) 2] c.cpu = reserve c.cpu := reserve_effect c.cpu
  rw [split, dataGrants_append, initial, dataGrants_append]
  exact ⟨⟨rfl, trivial⟩, storesValid, rfl, rfl, rfl, rfl, rfl, trivial⟩

structure ChildRegisters (upper : Bool) (t : CPU) : Prop where
  pc : t.pc = canonicalBase base
  sp : t.reg 2#5 = frameBase c.cpu
  input : t.reg 11#5 = (coefficient c.cpu upper).base
  output : t.reg 10#5 = (scratch c.cpu).base
  link : t.reg 1#5 = base + (if upper then 82#64 else 40#64)

set_option maxRecDepth 16000 in
theorem component_ready {t : CPU} {trace : List (List Access)} {upper : Bool}
    (run : LinkedRun base c.cpu trace t) (shape : ChildRegisters c upper t) : ChildPoint c upper t := by
  refine ⟨shape.pc, shape.sp, shape.input, shape.output, shape.link, fun r => c.keeps_image run (.canonical r),
    fun r => run.keeps_exec _ _ (c.executable (.canonical r)), run.scope_permissions c.permissions, ?_,
    fun p inside => run.keeps_read p 1 (c.readConstants p inside),
    fun p inside => run.keeps_read p 1 (c.readStack p inside),
    fun p inside => run.keeps_write p 1 (c.writeStack p inside), ?_, ?_, ?_⟩
  · intro p h
    have fit : (if upper then 48 else 0) + 48 ≤ (inputRegion c.cpu).bytes := by
      change (if upper then 48 else 0) + 48 ≤ 96
      cases upper <;> decide
    exact run.keeps_read p 1 (c.readInput _ (regionSlice_inside _ _ _ c.inputValid fit p h))
  · rw [c.keeps_coefficient run upper]
    cases upper
    · exact c.lowCanonical
    · exact c.highCanonical
  · exact (c.keeps_limbs run _ c.constantsValid (fun _ h => .inr (.inl h)) (by decide : 48 ≤ 56)).trans c.constants
  · exact (c.keeps_word run _ c.constantsValid (fun _ h => .inr (.inl h)) 48 (by decide : 48 + 8 ≤ 56)).trans c.inverse

def calledFirst (c : Invocation base) : CPU :=
  {(readyFirst (framed c.cpu)).put 1#5 (base + 40#64) with pc := canonicalBase base}

theorem first_effect : Crypto.Poly1305.RISCV64.execute firstTransfer c.cpu = calledFirst c := by
  rw [← lift_execute, first_exact, execute_append, first_ready]
  have site : (readyFirst (framed c.cpu)).pc = base + 36#64 := (first_facts c.cpu).pc.trans
    (congrArg (· + 36#64) c.pc)
  exact first_edge base _ site

theorem linked_register (s : CPU) (target link : Addr) (r : Crypto.RISCV64.Reg) :
    ({s.put 1#5 link with pc := target} : CPU).reg r = (s.put 1#5 link).reg r := rfl


private theorem called_register (r : Crypto.RISCV64.Reg) (notZero : r ≠ 0#5) (notLink : r ≠ 1#5) :
    (calledFirst c).reg r = (readyFirst (framed c.cpu)).reg r := by
  unfold calledFirst
  change r ≠ (0 : Crypto.RISCV64.Reg) at notZero
  rw [linked_register, reg_put, if_neg notZero, if_neg notLink]

theorem first_registers : ChildRegisters c false (calledFirst c) := by
  have f := first_facts c.cpu
  refine ⟨rfl, (called_register c 2#5 (by decide) (by decide)).trans f.stack, ?_, ?_, ?_⟩
  · exact (called_register c 11#5 (by decide) (by decide)).trans (by
      rw [f.lowInput]
      simp [coefficient, inputRegion, regionSlice])
  · exact (called_register c 10#5 (by decide) (by decide)).trans (f.scratch.trans (scratch_location c.cpu).symm)
  · rw [calledFirst, linked_register, reg_put]
    rfl

theorem first_destination : (calledFirst c).reg 9#5 = c.cpu.reg 10#5 :=
  (called_register c 9#5 (by decide) (by decide)).trans (first_facts c.cpu).output

theorem first_source : (calledFirst c).reg 18#5 = c.cpu.reg 11#5 :=
  (called_register c 18#5 (by decide) (by decide)).trans (first_facts c.cpu).savedInput

theorem first_memory : (calledFirst c).mem = Crypto.BlsFpCanonical.RISCV64.frameMemory c.cpu :=
  (first_facts c.cpu).memory

theorem first_path :
    ∃ seen, LinkedRun base c.cpu seen (calledFirst c) ∧ ChildPoint c false (calledFirst c) ∧
      seen = Crypto.Poly1305.RISCV64.observations firstTransfer c.cpu := by
  obtain ⟨seen, run⟩ := fragment_replay first_checked (by simpa using c.pc)
    (c.images .beforeFlag) (c.code_grants .beforeFlag) (first_grants c)
  rw [first_effect c] at run
  have linked : LinkedRun base c.cpu (seen ++ []) (calledFirst c) :=
    LinkedRun.segment (image := .beforeFlag) trivial run (.done _)
  exact ⟨_, linked, component_ready c linked (first_registers c), by simpa only [List.append_nil] using run.observations_eq⟩

end Crypto.BlsFp2Sgn0.RISCV64
