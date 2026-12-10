import Proofs.BlsFp2SignBit.RISCVStandardComponentRun
import Proofs.BlsFp2SignBit.RISCVStandardParentMemory
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access reg_put)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (DataGrants execute dataGrants_append fragment_replay Op)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.BlsFpCanonical.RISCV64 (saved phase_grants)
open Crypto.Kzg.FrCanonical.RISCV64 (write_window)

variable {base : Addr} (c : Invocation base)

def outerFrame (s : CPU) := regionSlice (stackRegion s) 400 128

theorem outer_location (s : CPU) : (outerFrame s).base = frameBase s := by
  simpa [outerFrame, componentOutput] using component_output_location s false

theorem outer_aligned : (outerFrame c.cpu).base.toNat % 8 = 0 := by
  rw [outer_location, frameBase, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  have aligned := c.stackAlign
  change (2 ^ 64 - 128 + (c.cpu.reg 2#5).toNat) % 8 = 0
  omega

theorem outer_valid : (outerFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stackValid (by decide : 400 + 128 ≤ 528)

theorem outer_inside (p : Addr) (held : (outerFrame c.cpu).Contains p) : (stackRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stackValid (by decide : 400 + 128 ≤ 528) p held

private theorem reserved_stack (s : CPU) : (reserved s).reg 2#5 = frameBase s := by
  change (s.put 2#5 (frameBase s)).reg 2#5 = _
  simp [reg_put]

theorem first_grants : DataGrants firstTransfer c.cpu := by
  have windows : SizedWindows 128 [] [2#5] (reserved c.cpu) := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned fits
    obtain rfl := List.mem_singleton.mp member
    rw [reserved_stack, ← outer_location]
    exact write_window c.cpu (outerFrame c.cpu) (outer_valid c) (outer_aligned c)
      (fun p held => c.writeStack p (outer_inside c p held)) off aligned fits
  have storesValid := phase_grants (ops := stores saved.zipIdx) windows (by decide +kernel)
  have split : firstTransfer = [scalar (.addi 2 2 (-128#64)) 2] ++ (stores saved.zipIdx ++ (firstArgs ++ [firstCall])) := rfl
  have initial : execute [scalar (.addi 2 2 (-128#64)) 2] c.cpu = reserved c.cpu := by
    simp [execute, scalar, reserved, frameBase, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, BitVec.sub_eq_add_neg]
  rw [split, dataGrants_append, initial, dataGrants_append]
  exact ⟨⟨rfl, trivial⟩, storesValid, rfl, rfl, rfl, rfl, rfl, trivial⟩

structure ChildRegisters (upper : Bool) (t : CPU) : Prop where
  pc : t.pc = signBase base
  sp : t.reg 2#5 = frameBase c.cpu
  input : t.reg 10#5 = (coefficient c.cpu upper).base
  output : t.reg 11#5 = (componentOutput c.cpu upper).base
  link : t.reg 1#5 = base + (if upper then 50#64 else 40#64)

set_option maxRecDepth 16000 in
theorem component_ready {t : CPU} {trace : List (List Access)} {upper : Bool}
    (run : LinkedRun base c.cpu trace t) (shape : ChildRegisters c upper t) : ChildPoint c upper t := by
  refine ⟨shape.pc, shape.sp, shape.input, shape.output, shape.link, fun r => c.keeps_image run (.sign r),
    fun r => run.keeps_exec _ _ (c.executable (.sign r)), run.scope_permissions c.permissions, ?_,
    fun p inside => run.keeps_read p 1 (c.readConstants p inside),
    fun p inside => run.keeps_read p 1 (c.readChildConstants p inside),
    fun p inside => run.keeps_read p 1 (c.readStack p inside),
    fun p inside => run.keeps_write p 1 (c.writeStack p inside), ?_, ?_, ?_, ?_, ?_⟩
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
  · exact (c.keeps_limbs run _ c.childConstantsValid (fun _ h => .inr (.inr (.inr h))) (by decide : 48 ≤ 56)).trans c.childConstants
  · exact (c.keeps_word run _ c.childConstantsValid (fun _ h => .inr (.inr (.inr h))) 48 (by decide : 48 + 8 ≤ 56)).trans c.childInverse

def calledFirst (c : Invocation base) : CPU := { (firstState (framed c.cpu)).put 1#5 (base + 40#64) with pc := signBase base }

theorem first_effect : execute firstTransfer c.cpu = calledFirst c := by
  rw [firstTransfer, execute_append, first_ready]
  have site : (firstState (framed c.cpu)).pc = base + 36#64 := by
    simp only [firstState, framed, c.pc, BitVec.add_assoc]
    rfl
  exact first_edge base _ site

private theorem framed_register (s : CPU) (r : Crypto.RISCV64.Reg) :
    (framed s).reg r = (s.put 2#5 (frameBase s)).reg r := rfl

private theorem first_state_register (s : CPU) (r : Crypto.RISCV64.Reg) :
    (firstState s).reg r =
      ((((s.put 9#5 (s.reg 11#5)).put 18#5 (s.reg 10#5)).put 10#5 (s.reg 10#5)).put 11#5 (s.reg 2#5)).reg r := rfl

theorem linked_register (s : CPU) (target link : Addr) (r : Crypto.RISCV64.Reg) :
    ({s.put 1#5 link with pc := target} : CPU).reg r = (s.put 1#5 link).reg r := rfl

private theorem called_register (r : Crypto.RISCV64.Reg) :
    (calledFirst c).reg r = ((firstState (framed c.cpu)).put 1#5 (base + 40#64)).reg r :=
  linked_register (firstState (framed c.cpu)) (signBase base) (base + 40#64) r

theorem first_registers : ChildRegisters c false (calledFirst c) := by
  have sp := component_output_location c.cpu false
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [called_register, reg_put, first_state_register, framed_register, ite_false, ite_true]
  · simp (config := {decide := true}) [called_register, reg_put, first_state_register, framed_register,
      coefficient, inputRegion, regionSlice]
  · simp (config := {decide := true}) [called_register, reg_put, first_state_register, framed_register, sp, frameBase]
  · simp (config := {decide := true}) [called_register, reg_put]

theorem first_destination : (calledFirst c).reg 9#5 = c.cpu.reg 11#5 := by
  simp (config := {decide := true}) [called_register, first_state_register, framed_register, reg_put]

theorem first_source : (calledFirst c).reg 18#5 = c.cpu.reg 10#5 := by
  simp (config := {decide := true}) [called_register, first_state_register, framed_register, reg_put]

theorem first_path :
    ∃ seen, LinkedRun base c.cpu seen (calledFirst c) ∧ ChildPoint c false (calledFirst c) ∧
      seen = Crypto.Poly1305.RISCV64.observations firstTransfer c.cpu := by
  obtain ⟨seen, run⟩ := fragment_replay prefix_checked (by simpa using c.pc)
    (c.images .wrapper) (c.code_grants .wrapper) (first_grants c)
  rw [first_effect c] at run
  have linked := LinkedRun.segment (image := .wrapper) run (.done _)
  exact ⟨_, linked, component_ready c linked (first_registers c), by simpa only [List.append_nil] using run.observations_eq⟩

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
