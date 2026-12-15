import Proofs.BlsFinalExponentiation.ARMGuard

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12CyclotomicPow.ARM64 (readable_bytes save_alignment PlatformFrame)
open Crypto.HMACSHA256.ARM64 (restoreCode frameMem read64_eq_of_cells frameReturnEvents
  savedRegister restored_register return_code restoreState restore_code_events writeWords_word)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Arm64 (State)

variable {base : Word}

structure AtRestore (c : Invocation base) (s : State) (events : List InstructionObservation) : Prop where
  path : LinkedExecution base c.cpu events s
  pc : s.pc = base + 348#64
  stack : s.sp = c.cpu.sp - 96#64
  live : s.status = .Running
  saved : ∀ p, (saves c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p
  platform : PlatformFrame c.cpu s
  outcome : Outcome (buffers c.cpu c.size) c.cpu.mem s.mem (s.readReg64 .x0)
  outside : ∀ p, ¬(parameters base c.cpu c.size).exclusive p → s.mem.cells p = c.cpu.mem.cells p

structure NativeResult (c : Invocation base) (t : State) : Prop where
  pc : t.pc = c.cpu.readReg64 .lr
  stack : t.sp = c.cpu.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : PlatformFrame c.cpu t
  outcome : Outcome (buffers c.cpu c.size) c.cpu.mem t.mem (t.readReg64 .x0)
  outside : ∀ p, ¬(parameters base c.cpu c.size).exclusive p → t.mem.cells p = c.cpu.mem.cells p

def finalTrace (base sp ret : Word) := frameReturnEvents (base + 348#64) (sp - 96#64) 96#64 ret

theorem finish (c : Invocation base) {s : State} {events : List InstructionObservation}
    (h : AtRestore c s events) :
    ∃ t, LinkedExecution base c.cpu (events ++ finalTrace base c.cpu.sp (c.cpu.readReg64 .lr)) t ∧
      NativeResult c t := by
  have aligned : s.spAligned = true := by
    rw [State.spAligned,h.stack]
    simp [save_alignment _ (eq_of_beq c.stackAligned)]
  have reads (i : Fin 12) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    apply path_readable h.path
    apply readable_bytes
    intro j hj
    apply c.readExclusive
    left
    apply c.save_inside
    rw [h.stack,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.saveValid _ (by change _ < 96; omega)
  have words (i : Fin 12) : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    have agrees : s.mem.read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 (s.sp + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells _
      intro j
      apply h.saved
      rw [h.stack,BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.saveValid _ (by change _ < 96; omega)
    rw [agrees,h.stack]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have done := return_code s 96#64 aligned reads
  have obs := restore_code_events s 96#64 aligned reads
  rw [show s.mem.read64 (s.sp + 8#64) = c.cpu.readReg64 .lr from words 1, h.pc, h.stack] at obs
  have trace := linear_path fragments.2.2.2.2.2.2 h.pc (h.path.keeps_code (c.loaded .wrapper))
    (by rw [done]; exact h.live)
  rw [obs,done] at trace
  have stable := decoded_register_frame (fun n => n == 18) (restoreCode 96#64) s (by decide +kernel)
  rw [done] at stable
  refine ⟨_,h.path.append trace,words 1,?_,h.live,fun i => (restored_register _ _ i).trans (words i),
    h.platform.trans ⟨stable.regs 18#5 (by decide),stable.vectors,stable.fpsr,stable.threadPointer⟩,
    h.outcome,h.outside⟩
  change s.sp + 96#64 = c.cpu.sp
  rw [h.stack,BitVec.sub_add_cancel]

end Crypto.BlsFinalExponentiation.ARM64
