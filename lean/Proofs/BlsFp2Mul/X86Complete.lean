import Proofs.BlsFp2Mul.X86Body
import Proofs.BlsFp2Mul.X86CopyPath
import Proofs.BlsFp2Mul.ScalarCopy

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 platformState savedReg)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_live restored_register
  frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)

def copiedState (s : Cpu) := afterCopy (bodyState s 8)
def finishCpu (s : Cpu) := execute (returnCode 200#64 7) s
def complete (s : Cpu) := finishCpu (copiedState s)

structure NativeResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : (coeffs (byteView out.mem) (layout c.cpu).destination).values =
    reference (coeffs (byteView c.cpu.mem) (layout c.cpu).left).bytes
      (coeffs (byteView c.cpu.mem) (layout c.cpu).right).bytes
  returns : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  memory : ∀ p, (parameters c.cpu).protected p → ¬ (parameters c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

def exitEvents (s : Cpu) : List Event :=
  observations outputCopy (bodyState s 8) ++ observations (returnCode 200#64 7) (copiedState s)

def CallObservation (s : Cpu) (authority : Authority) (events : List Event) : Prop :=
  ∃ body, BodyObservation s authority 8 body ∧ events = body ++ exitEvents s

private theorem restore_address {base : Val} (c : Invocation base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).work) :
    copied.regs.get .rsp + 200#64 + 48#64 = (linkRegion c.cpu).base := by
  rw [stack]
  change c.cpu.regs.get .rsp - 248#64 + 200#64 + 48#64 = c.cpu.regs.get .rsp
  bv_omega

private theorem saved_link {base : Val} (c : Invocation base) {copied : Cpu} {events : List Event}
    (through : Path c.cpu c.authority c.cpu events copied) :
    copied.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  have held := caller_region_contains_offset _ c.linkValid j.val j.isLt
  apply through.outer_frame c.scopeAuthority
  rintro (output | scratch)
  · exact c.outputLink _ ⟨output, held⟩
  · exact c.stackLink _ ⟨scratch, held⟩

private theorem saved_word {base : Val} (c : Invocation base) {body copied : Cpu}
    (facts : BodyFacts c.cpu body 8) (copy : CopyResult c.cpu body copied) (i : Fin 6) :
    copied.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have retain : copied.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q
        (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro j
    have held : (parentSpill c.cpu).Contains
        (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j.val) := by
      rw [← frame_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      have max : savedOffset i ≤ 40 := by fin_cases i <;> decide
      exact caller_region_contains_offset _ (parent_valid c) _ (by
        change savedOffset i + j.val < 48
        have := j.isLt
        omega)
    rw [copy.memory]
    have valid : (fieldRegion ((layout c.cpu).destination + 48#64)).Valid := coeff_valid _ c.outputValid 1
    apply Eq.trans (copied_outside (byteView body.mem) ((layout c.cpu).destination + 48#64)
      ((layout c.cpu).work + 96#64) 6 valid _ ?_) (facts.saved _ held)
    intro touched
    exact c.stackOutput _ ⟨inside_parent c held, coeff_inside _ c.outputValid 1 _ touched⟩
  rw [retain, ← frame_saved_memory .entry]
  exact frame_saved_word .entry c.cpu i

private theorem final_value {base : Val} (c : Invocation base) {body copied : Cpu}
    (facts : BodyFacts c.cpu body 8) (copy : CopyResult c.cpu body copied) :
    (coeffs (byteView copied.mem) (layout c.cpu).destination).values =
      reference (coeffs (byteView c.cpu.mem) (layout c.cpu).left).bytes
        (coeffs (byteView c.cpu.mem) (layout c.cpu).right).bytes := by
  rw [copy.memory, copy_values (layout_valid c), facts.values]
  exact slots_finish _ _ _

private theorem restored_pc {base : Val} (c : Invocation base) {copied : Cpu}
    (addr : copied.regs.get .rsp + 200#64 + 48#64 = (linkRegion c.cpu).base)
    (link : copied.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base) :
    (restoredState copied 200#64 7).rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  rw [(restored_stack_and_link copied 200#64 7).2.1, addr, link]

private theorem restored_sp {base : Val} (c : Invocation base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).work) :
    (restoredState copied 200#64 7).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
  rw [(restored_stack_and_link copied 200#64 7).1, stack]
  change c.cpu.regs.get .rsp - 248#64 + 200#64 + 56#64 = c.cpu.regs.get .rsp + 8#64
  bv_omega

private theorem restored_saved {base : Val} (c : Invocation base) {body copied : Cpu}
    (facts : BodyFacts c.cpu body 8) (copy : CopyResult c.cpu body copied) (i : Fin 6) :
    (restoredState copied 200#64 7).regs.get (savedReg i) = c.cpu.regs.get (savedReg i) := by
  rw [restored_register, copy.stack]
  have address : (layout c.cpu).work + 200#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    simp only [layout, savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-248#64) 200#64, show -248#64 + 200#64 = -48#64 by decide]
  rw [address]
  exact saved_word c facts copy i

private theorem protected_result {base : Val} (c : Invocation base) {body copied : Cpu} {past : List Event}
    (through : Path c.cpu c.authority c.cpu past copied)
    (facts : BodyFacts c.cpu body 8) (copy : CopyResult c.cpu body copied) :
    Path c.cpu c.authority copied (observations (returnCode 200#64 7) copied) (finishCpu copied) ∧
      NativeResult c (finishCpu copied) := by
  have whereLink := restore_address c copy.stack
  have originalLink := saved_link c through
  have canonicalLink : canonical (copied.mem.readSize .q (copied.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [whereLink, originalLink]
    exact c.returnCanonical
  have finish : finishCpu copied = restoredState copied 200#64 7 :=
    caller_leave_execution copied _ _ copy.live canonicalLink
  have living : (finishCpu copied).ms = none := by rw [finish, restored_live]; exact copy.live
  obtain ⟨_, observed, exit⟩ := wrapper_fragment (through.keeps_placed c.placed) wrapper_fragments.2.2.1 copy.pc
    (leave_grants c copy.live copy.stack) wrapper_fragments.2.2.2 (show _ = finishCpu copied from rfl) living
  rw [wrapper_observation observed wrapper_fragments.2.2.2] at exit
  have total := through.append exit
  have eqMemory : (finishCpu copied).mem = copied.mem := by
    rw [finish, (restored_stack_and_link copied 200#64 7).2.2]
  exact ⟨exit, ⟨by rw [eqMemory]; exact final_value c facts copy,
    finish.symm ▸ restored_pc c whereLink originalLink, finish.symm ▸ restored_sp c copy.stack,
    living, fun i => finish.symm ▸ restored_saved c facts copy i, total.platform,
    fun p _ outside => total.outer_frame c.scopeAuthority p outside⟩⟩

attribute [local irreducible] bodyState afterCopy finishCpu

private theorem finish_full {base : Val} (c : Invocation base)
    {body : Cpu} {events : List Event}
    (before : Path c.cpu c.authority c.cpu events body) (facts : BodyFacts c.cpu body 8) :
    ∃ suffix, Path c.cpu c.authority body suffix (finishCpu (afterCopy body)) ∧
      NativeResult c (finishCpu (afterCopy body)) ∧
      suffix = observations outputCopy body ++ observations (returnCode 200#64 7) (afterCopy body) := by
  obtain ⟨copy, factsCopy⟩ := copy_result c facts.pointers facts.pc facts.live (before.keeps_placed c.placed)
  obtain ⟨endPath, result⟩ := protected_result c (before.append copy) facts factsCopy
  exact ⟨_, copy.append endPath, result, rfl⟩

theorem full_execution {base : Val} (c : Invocation base) :
    ∃ events, Path c.cpu c.authority c.cpu events (complete c.cpu) ∧ NativeResult c (complete c.cpu) ∧
      CallObservation c.cpu c.authority events := by
  obtain ⟨events, before, facts, observation⟩ := body_run c 8 (by decide)
  obtain ⟨suffix, after, result, seen⟩ := finish_full c before facts
  exact ⟨events ++ suffix, before.append after, result, ⟨events, observation, congrArg (events ++ ·) seen⟩⟩

end Crypto.BlsFp2Mul.X86_64
