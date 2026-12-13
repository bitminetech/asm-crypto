import Proofs.BlsFpPow.X86StandardStatus
import Proofs.BlsFp2MulStandard.X86Body

namespace Crypto.BlsFp2MulStandard.X86_64

open Crypto.BlsFp2SquareStandard.X86_64 (wrapper_observation)
open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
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

def finishCpu (s : Cpu) := execute finish s
def complete (sha : Bool) (s : Cpu) := finishCpu (afterBody sha s)

structure NativeResult {sha : Bool} {base : Val} (c : Resources sha base) (out : Cpu) : Prop where
  value : (coeffs (byteView out.mem) (layout c.cpu).destination).values =
    ethlibReference (coeffs (byteView c.cpu.mem) (layout c.cpu).left).bytes
      (coeffs (byteView c.cpu.mem) (layout c.cpu).right).bytes
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  memory : ∀ p, (parameters sha c.cpu).protected p → ¬ (parameters sha c.cpu).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

def CallObservation (sha : Bool) (s : Cpu) (authority : Authority) (events : List Event) : Prop :=
  ∃ body, BodyObservation sha s authority body ∧ events = body ++ observations finish (afterBody sha s)

private theorem restore_address {sha : Bool} {base : Val} (c : Invocation sha base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).work) :
    copied.regs.get .rsp + 200#64 + 48#64 = (linkRegion c.cpu).base := by
  rw [stack]
  change c.cpu.regs.get .rsp - 248#64 + 200#64 + 48#64 = c.cpu.regs.get .rsp
  bv_omega

theorem outer_frame {sha : Bool} {start curr out : Cpu} {a : Authority} {events : List Event}
    (path : Path sha start a curr events out) {scope : BorrowScope}
    (grants : Crypto.HMACSHA256.X86_64.ScopedAuthority scope a) (p : Val) (away : ¬scope.exclusive p) :
    (byteView out.mem).cells p = (byteView curr.mem).cells p := by
  have same := path.keeps_unwritable p (fun written => away (grants.write p written))
  simp only [byteView, Arm64.Memory.ofFn, same]

private theorem saved_link {sha : Bool} {base : Val} (c : Invocation sha base) {copied : Cpu} {events : List Event}
    (through : Path sha c.cpu c.authority c.cpu events copied) :
    copied.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells _
  intro j
  have held := caller_region_contains_offset _ c.linkValid j.val j.isLt
  apply outer_frame through c.scopeAuthority
  rintro (output | scratch)
  · exact c.outputLink _ ⟨output, held⟩
  · exact c.stackLink _ ⟨scratch, held⟩

private theorem restored_pc {sha : Bool} {base : Val} (c : Invocation sha base) {copied : Cpu}
    (addr : copied.regs.get .rsp + 200#64 + 48#64 = (linkRegion c.cpu).base)
    (link : copied.mem.readSize .q (linkRegion c.cpu).base = c.cpu.mem.readSize .q (linkRegion c.cpu).base) :
    (restoredState copied 200#64 7).rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base := by
  rw [(restored_stack_and_link copied 200#64 7).2.1, addr, link]

private theorem restored_sp {sha : Bool} {base : Val} (c : Invocation sha base) {copied : Cpu}
    (stack : copied.regs.get .rsp = (layout c.cpu).work) :
    (restoredState copied 200#64 7).regs.get .rsp = c.cpu.regs.get .rsp + 8#64 := by
  rw [(restored_stack_and_link copied 200#64 7).1, stack]
  change c.cpu.regs.get .rsp - 248#64 + 200#64 + 56#64 = c.cpu.regs.get .rsp + 8#64
  bv_omega

private theorem body_frame {sha : Bool} {base : Val} (c : Invocation sha base) (body : Body c) (p : Val)
    (held : (parentSpill c.cpu).Contains p) : (byteView (afterBody sha c.cpu).mem).cells p = (spillMemory c.cpu).cells p := by
  have noSpill : ¬(childSpill c.cpu).Contains p := by
    intro h
    exact slices_disjoint (stackRegion c.cpu) 0 64 264 48 c.stackValid (by decide)
      (by change _ ≤ 312; decide) (by decide) (by decide) p ⟨h, held⟩
  have noWrite (site : Site) (hit : (fieldAt c.cpu site.arguments.result).Contains p) : False := by
    rcases in_result_region c site p hit with scratch | output
    · rw [scratch_region] at scratch
      exact slices_disjoint (stackRegion c.cpu) 64 192 264 48 c.stackValid (by decide)
        (by change _ ≤ 312; decide) (by decide) (by decide) p ⟨scratch, held⟩
    · exact c.stackOutput p ⟨inside_parent c held, output⟩
  have step (site : Site) {s t : Arm64.Memory} (run : ScalarStep site (layout c.cpu) (childSpill c.cpu) s t) :
      t.cells p = s.cells p := (run.store.outside p (noWrite site)).trans (run.spillFrame p noSpill)
  have initial : (byteView (captured c.cpu).mem).cells p = (spillMemory c.cpu).cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) (capture_memory _ c.live)
  exact (step .real body.real.scalar).trans ((step .imaginary body.imaginary.scalar).trans ((step .crossMinusLow body.crossMinusLow.scalar).trans ((step .high body.high.scalar).trans ((step .low body.low.scalar).trans ((step .cross body.cross.scalar).trans ((step .rightSum body.rightSum.scalar).trans ((step .leftSum body.leftSum.scalar).trans (initial))))))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2400000 in
private theorem saved_word {sha : Bool} {base : Val} (c : Invocation sha base) (body : Body c) (i : Fin 6) :
    (afterBody sha c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) = c.cpu.regs.get (savedReg i) := by
  have retain : (afterBody sha c.cpu).mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) =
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

private theorem restore_slot {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu}
    (sp : curr.regs.get .rsp = (layout c.cpu).work) (i : Fin 6) :
    (restoredState curr 200#64 7).regs.get (savedReg i) =
      curr.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i)) := by
  rw [restored_register, sp]
  have exactAddress : (layout c.cpu).work + 200#64 + BitVec.ofNat 64 (8 * (5 - i.val)) =
      savedBase c.cpu + BitVec.ofNat 64 (savedOffset i) := by
    simp only [layout, savedBase, savedOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-248#64) 200#64, show -248#64 + 200#64 = -48#64 by decide]
  rw [exactAddress]

structure Finished {sha : Bool} {base : Val} (c : Invocation sha base) (s t : Cpu) : Prop where
  status : t.regs.get .rax = 0#64
  ret : t.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : t.ms = none
  mem : t.mem = s.mem
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset i))

set_option maxRecDepth 16000 in
theorem leave_body {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} {past : List Event}
    (prefixPath : Path sha c.cpu c.authority c.cpu past curr) (pc : curr.rip = c.cpu.rip + 178#64)
    (stack : curr.regs.get .rsp = (layout c.cpu).work) (live : curr.ms = none) :
    Path sha c.cpu c.authority curr (observations finish curr) (finishCpu curr) ∧
      Finished c curr (finishCpu curr) := by
  have pos := restore_address c stack
  have link := saved_link c prefixPath
  have can : canonical (curr.mem.readSize .q (curr.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [pos, link]
    exact c.returnCanonical
  have coreStack : (cleared curr).regs.get .rsp = (layout c.cpu).work := by
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using stack
  have ready : (cleared curr).ms = none := live
  have cando : canonical ((cleared curr).mem.readSize .q ((cleared curr).regs.get .rsp + 200#64 + 48#64)) = true := by
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using can
  have state : finishCpu curr = restoredState (cleared curr) 200#64 7 := by
    change execute (returnCode 200#64 7) (step zeroStatus curr) = _
    rw [clear_effect curr live]
    exact caller_leave_execution _ _ _ ready cando
  have running : (finishCpu curr).ms = none := by rw [state, restored_live]; exact live
  have grants : DataGrants c.authority finish curr := by
    refine ⟨⟨[], rfl, by simp⟩, ?_⟩
    change DataGrants c.authority (returnCode 200#64 7) (step zeroStatus curr)
    rw [clear_effect curr live]
    exact leave_grants c ready coreStack
  obtain ⟨_, replay, path⟩ := wrapper_fragment (Path.keeps_placed prefixPath c.placed) (wrapper_fragments sha).2.1 pc
    grants (show _ = finishCpu curr from rfl) running
  rw [wrapper_observation replay (wrapper_fragments sha).2.2] at path
  have status : (restoredState (cleared curr) 200#64 7).regs.get .rax = 0#64 := by
    rw [Crypto.HMACSHA256.X86_64.restored_status]
    simp only [cleared, Regs.get_set_same]
  exact ⟨path, ⟨state.symm ▸ status,
    state.symm ▸ restored_pc c (restore_address c coreStack) link,
    state.symm ▸ restored_sp c coreStack, running,
    state.symm ▸ (restored_stack_and_link (cleared curr) 200#64 7).2.2,
    fun i => state.symm ▸ restore_slot c coreStack i⟩⟩

attribute [local irreducible] afterBody finishCpu

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem full_execution {sha : Bool} {base : Val} (c : Invocation sha base) :
    ∃ events, Path sha c.cpu c.authority c.cpu events (complete sha c.cpu) ∧
      NativeResult c.toResources (complete sha c.cpu) ∧ CallObservation sha c.cpu c.authority events := by
  obtain ⟨seen, prefixPath, ⟨body⟩, observation⟩ := run_body c
  have pc : (afterBody sha c.cpu).rip = c.cpu.rip + 178#64 := body.real.pc
  obtain ⟨tail, abi⟩ := leave_body c prefixPath pc body.real.pointers.scratch body.real.live
  have full := prefixPath.append tail
  have value : (coeffs (byteView (complete sha c.cpu).mem) (layout c.cpu).destination).values =
      ethlibReference (coeffs (byteView c.cpu.mem) (layout c.cpu).left).bytes
      (coeffs (byteView c.cpu.mem) (layout c.cpu).right).bytes := by
    change (coeffs (byteView (finishCpu (afterBody sha c.cpu)).mem) (layout c.cpu).destination).values = _
    rw [abi.mem]
    exact body_value c body
  exact ⟨_, full, ⟨value, abi.status, abi.ret, abi.sp, abi.live, fun i => (abi.saved i).trans (saved_word c body i),
    full.keeps_platform, fun q _ outside => outer_frame full c.scopeAuthority q outside⟩, ⟨seen, observation, rfl⟩⟩

end Crypto.BlsFp2MulStandard.X86_64
