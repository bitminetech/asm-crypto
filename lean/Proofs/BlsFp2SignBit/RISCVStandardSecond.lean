import Proofs.BlsFp2SignBit.RISCVStandardStart
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU reg_put)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.Keccak256 (byteLength)

variable {base : Addr} {c : Invocation base}

structure AfterFirst (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 40#64
  stack : s.reg 2#5 = frameBase c.cpu
  output : s.reg 9#5 = (outputRegion c.cpu).base
  input : s.reg 18#5 = (inputRegion c.cpu).base

theorem first_returns {s : CPU} {g : ChildPoint c false (calledFirst c)} (out : ComponentResult g s) : AfterFirst c s :=
  ⟨out.returns.trans g.link, out.stack.trans g.sp, (out.saved (2 : Fin 13)).trans (first_destination c),
    (out.saved (3 : Fin 13)).trans (first_source c)⟩

def calledSecond (_ : Invocation base) (s : CPU) : CPU := { (secondState s).put 1#5 (base + 50#64) with pc := signBase base }

private theorem second_effect {s : CPU} (ready : AfterFirst c s) :
    execute secondTransfer s = calledSecond c s := by
  rw [secondTransfer, execute_append, second_ready]
  have site : (secondState s).pc = base + 46#64 := by
    change s.pc + 6#64 = _
    rw [ready.pc, BitVec.add_assoc]
    rfl
  exact second_edge base _ site

theorem second_register (s : CPU) (r : Crypto.RISCV64.Reg) :
    (calledSecond c s).reg r =
      (((s.put 10#5 (s.reg 18#5 + 48#64)).put 11#5 (s.reg 2#5 + 8#64)).put 1#5 (base + 50#64)).reg r :=
  linked_register (secondState s) (signBase base) (base + 50#64) r

theorem second_registers {s : CPU} (ready : AfterFirst c s) : ChildRegisters c true (calledSecond c s) := by
  have address := component_output_location c.cpu true
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simpa (config := {decide := true}) [second_register, reg_put] using ready.stack
  · simpa (config := {decide := true}) [second_register, reg_put, coefficient, regionSlice] using
      congrArg (· + 48#64) ready.input
  · simpa (config := {decide := true}) [second_register, reg_put, address, frameBase] using congrArg (· + 8#64) ready.stack
  · simp (config := {decide := true}) [second_register, reg_put]

theorem second_destination {s : CPU} (ready : AfterFirst c s) :
    (calledSecond c s).reg 9#5 = (outputRegion c.cpu).base := by
  simpa (config := {decide := true}) [second_register, reg_put] using ready.output

theorem second_source {s : CPU} (ready : AfterFirst c s) :
    (calledSecond c s).reg 18#5 = (inputRegion c.cpu).base := by
  simpa (config := {decide := true}) [second_register, reg_put] using ready.input

theorem keep_wrapper {s : CPU} {seen : List (List Access)} (path : LinkedRun base c.cpu seen s) :
    CodeGrants executable base s := by
  refine ⟨c.imageAlign .wrapper, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  have held := path.keeps_exec _ _ (c.executable .wrapper)
  exact fun i fits => (allPerm_true_iff _ _ _ _).mp held i (by change i < byteLength executable + 2; omega)

theorem second_path {s : CPU} {prior : List (List Access)}
    (path : LinkedRun base c.cpu prior s) (ready : AfterFirst c s) :
    ∃ seen, LinkedRun base s seen (calledSecond c s) ∧ ChildPoint c true (calledSecond c s) ∧
      seen = Crypto.Poly1305.RISCV64.observations secondTransfer s := by
  obtain ⟨seen, run⟩ := fragment_replay second_checked ready.pc (c.keeps_image path .wrapper) (keep_wrapper path)
    ⟨rfl, rfl, rfl, trivial⟩
  rw [second_effect ready] at run
  have linked := LinkedRun.segment (image := .wrapper) run (.done _)
  exact ⟨_, linked, component_ready c (path.append linked) (second_registers ready), by simpa only [List.append_nil] using run.observations_eq⟩

private theorem keeps_low_slot {s t : CPU} {h : ChildPoint c true (calledSecond c s)}
    (run : ComponentResult h t) : t.mem.read64 (componentOutput c.cpu false).base = s.mem.read64 (componentOutput c.cpu false).base := by
  apply read64_eq_of_cells
  intro i
  apply run.frame
  intro touched
  have low := caller_region_contains_offset _ (regionSlice_valid _ _ _ c.stackValid (by decide : 400 + 8 ≤ 528)) i.val i.isLt
  rcases touched with output | stack
  · rw [h.output_region] at output
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 400 + 8 ≤ 408)
      (by decide : 408 + 8 ≤ 528) _ ⟨low, output⟩
  · rw [h.stack_region] at stack
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide : 0 + 400 ≤ 400)
      (by decide : 400 + 8 ≤ 528) _ ⟨stack, low⟩

structure BeforeSelect (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 50#64
  stack : s.reg 2#5 = frameBase c.cpu
  output : s.reg 9#5 = (outputRegion c.cpu).base
  input : s.reg 18#5 = (inputRegion c.cpu).base
  low : s.mem.read64 (componentOutput c.cpu false).base =
    Crypto.BlsFpSignBit.reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
  high : s.mem.read64 (componentOutput c.cpu true).base =
    Crypto.BlsFpSignBit.reference (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes

theorem second_returns {s t : CPU} {g : ChildPoint c false (calledFirst c)} {h : ChildPoint c true (calledSecond c s)}
    {first prior : List (List Access)} (ready : AfterFirst c s)
    (a : ComponentResult g s) (b : ComponentResult h t)
    (entry : LinkedRun base c.cpu first (calledFirst c)) (mid : LinkedRun base c.cpu prior (calledSecond c s)) :
    BeforeSelect c t := by
  refine ⟨b.returns.trans h.link, b.stack.trans h.sp, (b.saved (2 : Fin 13)).trans (second_destination ready),
    (b.saved (3 : Fin 13)).trans (second_source ready), ?_, ?_⟩
  · rw [keeps_low_slot b, a.word, c.keeps_coefficient entry false]
  · rw [b.word, c.keeps_coefficient mid true]

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
