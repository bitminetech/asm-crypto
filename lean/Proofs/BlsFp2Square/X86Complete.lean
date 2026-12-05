import Proofs.BlsFp2Square.X86Body

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 platformState savedReg)
open Crypto.AES128CTR.X86_64 (observations)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link restored_live restored_register
  frame_saved_memory frame_saved_word savedBase savedOffset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.BlsFp2Mul (fieldRegion coefficientAddress coeffs)

def finishCpu (s : Cpu) := execute (returnCode 200#64 7) s
def complete (s : Cpu) := finishCpu (afterBody s)

structure NativeResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : (coeffs (byteView out.mem) (layout c.cpu).output).values =
    reference (coeffs (byteView c.cpu.mem) (layout c.cpu).input).bytes
  returns : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  memory : ∀ p, (parameters c.cpu).protected p → ¬ (parameters c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

def CallObservation (s : Cpu) (authority : Authority) (events : List Event) : Prop :=
  ∃ body, BodyObservation s authority body ∧ events = body ++ observations (returnCode 200#64 7) (afterBody s)

private theorem restore_address {base : Val} (c : Invocation base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).scratch) :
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

private theorem restored_pc {base : Val} (c : Invocation base) {copied : Cpu}
    (addr : copied.regs.get .rsp + 200#64 + 48#64 = (linkRegion c.cpu).base)
    (link : copied.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base) :
    (restoredState copied 200#64 7).rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  rw [(restored_stack_and_link copied 200#64 7).2.1, addr, link]

private theorem restored_sp {base : Val} (c : Invocation base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).scratch) :
    (restoredState copied 200#64 7).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
  rw [(restored_stack_and_link copied 200#64 7).1, stack]
  change c.cpu.regs.get .rsp - 248#64 + 200#64 + 56#64 = c.cpu.regs.get .rsp + 8#64
  bv_omega

private theorem body_frame {base : Val} (c : Invocation base) (body : Body c) (p : Val)
    (held : (parentSpill c.cpu).Contains p) : (byteView (afterBody c.cpu).mem).cells p = (spillMemory c.cpu).cells p := by
  have noSpill : ¬(layout c.cpu).leafSpill.Contains p := by
    intro h
    exact slices_disjoint (stackRegion c.cpu) 0 64 264 48 c.stackValid (by decide)
      (by change _ ≤ 312; decide) (by decide) (by decide) p ⟨h, held⟩
  have noWrite (site : Site) (hit : (fieldRegion ((layout c.cpu).resolve site.arguments.result)).Contains p) : False := by
    rcases in_result_region c site p hit with scratch | output
    · rw [wrapperSlot, scratch_region] at scratch
      exact slices_disjoint (stackRegion c.cpu) 64 192 264 48 c.stackValid (by decide)
        (by change _ ≤ 312; decide) (by decide) (by decide) p ⟨scratch, held⟩
    · exact c.stackOutput p ⟨inside_parent c held, output⟩
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep site (layout c.cpu) s t) :
      t.cells p = s.cells p := (run.writes.outside p (noWrite site)).trans (run.spill p noSpill)
  have initial : (byteView (captured c.cpu).mem).cells p = (spillMemory c.cpu).cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) (capture_memory _ c.live)
  exact (((((step .imaginary body.imaginary.scalar).trans (step .real body.real.scalar)).trans
    (step .cross body.cross.scalar)).trans (step .difference body.difference.scalar)).trans (step .sum body.sum.scalar)).trans initial

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2400000 in
private theorem saved_word {base : Val} (c : Invocation base) (body : Body c) (i : Fin 6) :
    (afterBody c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have retain : (afterBody c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
      (Crypto.HMACSHA256.X86_64.pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro j
    apply body_frame c body
    rw [← frame_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
    have max : savedOffset i ≤ 40 := by fin_cases i <;> decide
    exact caller_region_contains_offset _ (parent_valid c) _ (by
      change savedOffset i + j.val < 48
      have := j.isLt
      omega)
  rw [retain, ← frame_saved_memory .entry]
  exact frame_saved_word .entry c.cpu i

private theorem restore_slot {base : Val} (c : Invocation base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).scratch) (i : Fin 6) :
    (restoredState curr 200#64 7).regs.get (savedReg i) =
      curr.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
  rw [restored_register, sp]
  have exactAddress : (layout c.cpu).scratch + 200#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    simp only [layout, savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-248#64) 200#64, show -248#64 + 200#64 = -48#64 by decide]
  rw [exactAddress]

structure Finished {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  ret : t.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : t.ms = none
  mem : t.mem = s.mem
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i))

set_option maxRecDepth 16000 in
theorem leave_body {base : Val} (c : Invocation base) {curr : Cpu} {past : List Event}
    (prefixPath : Path c.cpu c.authority c.cpu past curr) (pc : curr.rip = c.cpu.rip + 112#64)
    (stack : curr.regs.get .rsp = (layout c.cpu).scratch) (live : curr.ms = none) :
    Path c.cpu c.authority curr (observations (returnCode 200#64 7) curr) (finishCpu curr) ∧
      Finished c curr (finishCpu curr) := by
  have pos := restore_address c stack
  have link := saved_link c prefixPath
  have can : canonical (curr.mem.readSize .q (curr.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [pos, link]
    exact c.returnCanonical
  have state : finishCpu curr = restoredState curr 200#64 7 := caller_leave_execution _ _ _ live can
  have running : (finishCpu curr).ms = none := by rw [state, restored_live]; exact live
  obtain ⟨_, replay, path⟩ := wrapper_fragment (prefixPath.keeps_placed c.placed) wrapper_fragments.2.1 pc
    (leave_grants c live stack) wrapper_fragments.2.2 (show _ = finishCpu curr from rfl) running
  rw [wrapper_observation replay wrapper_fragments.2.2] at path
  exact ⟨path, ⟨state.symm ▸ restored_pc c pos link, state.symm ▸ restored_sp c stack, running,
    state.symm ▸ (restored_stack_and_link curr 200#64 7).2.2, fun i => state.symm ▸ restore_slot c stack i⟩⟩

attribute [local irreducible] afterBody finishCpu

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem full_execution {base : Val} (c : Invocation base) :
    ∃ events, Path c.cpu c.authority c.cpu events (complete c.cpu) ∧
      NativeResult c (complete c.cpu) ∧ CallObservation c.cpu c.authority events := by
  obtain ⟨seen, prefixPath, ⟨body⟩, observation⟩ := run_body c
  have pc : (afterBody c.cpu).rip = c.cpu.rip + 112#64 := body.imaginary.pc
  obtain ⟨tail, abi⟩ := leave_body c prefixPath pc body.imaginary.pointers.scratch body.imaginary.live
  have full := prefixPath.append tail
  have value : (coeffs (byteView (complete c.cpu).mem) (layout c.cpu).output).values =
      reference (coeffs (byteView c.cpu.mem) (layout c.cpu).input).bytes := by
    change (coeffs (byteView (finishCpu (afterBody c.cpu)).mem) (layout c.cpu).output).values = _
    rw [abi.mem]
    exact body_value c body
  exact ⟨_, full, ⟨value, abi.ret, abi.sp, abi.live, fun i => (abi.saved i).trans (saved_word c body i),
    full.platform, fun q _ outside => full.outer_frame c.scopeAuthority q outside⟩, ⟨seen, observation, rfl⟩⟩

end Crypto.BlsFp2Square.X86_64
