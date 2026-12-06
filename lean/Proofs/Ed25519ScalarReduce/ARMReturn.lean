import Proofs.Ed25519ScalarReduce.ARMLast
import Proofs.Ed25519ScalarReduce.ARMSave

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (decoded_keepsReadable)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister restored_register restoreState read64_eq_of_cells
  writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.Kzg.FrMul.ARM64 (clear)
open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)

def cleared (s : Arm64.State) := runDecoded [clear .x0] s
def returned (s : Arm64.State) := runDecoded release (afterFinalMultiply s)

theorem clear_effect (s : Arm64.State) :
    (cleared s).sp = s.sp ∧ (cleared s).mem = s.mem ∧
      (cleared s).status = s.status ∧ (cleared s).readReg64 .x0 = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

attribute [local irreducible] afterFinalMultiply afterAddition afterUpperMultiply afterFirstMultiply
  afterSnapshots finalMultiply

theorem Invocation.final_keeps_saved {base : Addr} (call : Invocation base) (p : Addr)
    (inside : (savedFrame call.cpu).Contains p) :
    (afterFinalMultiply call.cpu).mem.cells p = (frameMem call.cpu 96).cells p := by
  obtain ⟨words, memory, _⟩ := call.final_output
  rw [memory]
  have outside : ¬ (outputRegion call.cpu).Contains p :=
    fun hit => call.stackOutput p ⟨call.save_area_inside p inside, hit⟩
  have unchanged :
      (writeLimbs (finalMultiply call.cpu).mem (outputRegion call.cpu).base words).cells p =
        (finalMultiply call.cpu).mem.cells p :=
    writeWords_outside (finalMultiply call.cpu).mem (outputRegion call.cpu).base (wordAt words) 4 p
      (caller_outside_delta _ call.outputValid p outside)
  apply unchanged.trans
  rw [call.final_literal_memory]
  exact (call.write_keeps_saved _ oneWords 32 (by decide) p inside).trans
    (call.addition_keeps_saved p inside)

theorem Invocation.final_can_read {base : Addr} (call : Invocation base) (addr : Addr) (bytes : Nat)
    (granted : call.cpu.mem.canRead addr bytes = true) :
    (afterFinalMultiply call.cpu).mem.canRead addr bytes = true := by
  unfold afterFinalMultiply
  exact decoded_keepsReadable ScalarMul.ARM64.code (finalMultiply call.cpu) addr bytes
    (by decide +kernel) (call.final_setup_grants.read addr bytes granted)

theorem Invocation.restore_frame_sp {base : Addr} (call : Invocation base) :
    (cleared (afterFinalMultiply call.cpu)).sp + 128#64 = call.cpu.sp - 96#64 := by
  obtain ⟨_, _, _, _, _, stack⟩ := call.final_native_call
  rw [(clear_effect _).1, stack]
  change call.cpu.sp - 224#64 + 128#64 = call.cpu.sp - 96#64
  bv_omega

theorem release_code (s : Arm64.State)
    (aligned : ((((cleared s).sp + 128#64) &&& 15#64) == 0#64) = true)
    (readable : ∀ i : Fin 12,
      (cleared s).mem.canRead ((cleared s).sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded release s = restoreState (releaseLocals (cleared s) 128) 96 :=
  leave_caller (cleared s) 128 aligned readable

theorem Invocation.return_serial {base : Addr} (call : Invocation base) :
    returned call.cpu = restoreState (releaseLocals (cleared (afterFinalMultiply call.cpu)) 128) 96 := by
  let body := cleared (afterFinalMultiply call.cpu)
  have frame := call.restore_frame_sp
  have aligned : (((body.sp + (128#12).zeroExtend 64) &&& 15#64) == 0#64) = true := by
    change (((body.sp + 128#64) &&& 15#64) == 0#64) = true
    rw [frame]
    exact beq_iff_eq.mpr (Crypto.BlsG1Double.ARM64.aligned_sub call.cpu.sp 96#64
      (beq_iff_eq.mp call.alignedStack) (by decide +kernel))
  have readable (i : Fin 12) :
      body.mem.canRead (body.sp + (128#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change body.mem.canRead (body.sp + 128#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [frame, show body.mem = (afterFinalMultiply call.cpu).mem from (clear_effect _).2.1]
    apply call.final_can_read
    exact caller_region_read _ (savedFrame call.cpu) call.save_area_valid
      (fun p hit => call.stack.read p (call.save_area_inside p hit)) _ _ (by
        change 8 * i.val + 8 ≤ 96
        have := i.isLt
        omega)
  exact release_code (afterFinalMultiply call.cpu) aligned readable

structure ReturnFacts (initial done : Arm64.State) : Prop where
  pc : done.pc = initial.readReg64 .lr
  sp : done.sp = initial.sp
  status : done.status = .Running
  result : done.readReg64 .x0 = 0
  saved : ∀ i : Fin 12, done.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)

private theorem restored_observables (initial body : Arm64.State)
    (frame : (releaseLocals (cleared body) 128).sp = initial.sp - 96#64)
    (saved : ∀ i : Fin 12, body.mem.read64 ((savedFrame initial).base + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val))
    (live : body.status = .Running) :
    let restored := releaseLocals (cleared body) 128
    ReturnFacts initial (restoreState restored 96) ∧ (restoreState restored 96).mem = body.mem := by
  let restored := releaseLocals (cleared body) 128
  have atWord (i : Fin 12) :
      restored.mem.read64 (restored.sp + BitVec.ofNat 64 (8 * i.val)) =
        initial.readReg64 (savedRegister i.val) := by
    rw [show restored.sp = initial.sp - 96#64 from frame]
    exact saved i
  refine ⟨⟨atWord 1, ?_, live, rfl, fun i => (restored_register _ _ i).trans (atWord i)⟩, rfl⟩
  change restored.sp + 96#64 = initial.sp
  rw [show restored.sp = initial.sp - 96#64 from frame, BitVec.sub_add_cancel]

theorem Invocation.saved_words {base : Addr} (call : Invocation base) (i : Fin 12) :
    (afterFinalMultiply call.cpu).mem.read64 ((savedFrame call.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.readReg64 (savedRegister i.val) := by
  trans (frameMem call.cpu 96).read64 ((savedFrame call.cpu).base + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.final_keeps_saved _ (caller_region_contains_offset _ call.save_area_valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt
      have := j.isLt
      omega))
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem Invocation.return_facts {base : Addr} (call : Invocation base) :
    ReturnFacts call.cpu (returned call.cpu) ∧
      (returned call.cpu).mem = (afterFinalMultiply call.cpu).mem := by
  obtain ⟨_, _, _, _, live, _⟩ := call.final_native_call
  rw [call.return_serial]
  exact restored_observables call.cpu (afterFinalMultiply call.cpu)
    call.restore_frame_sp call.saved_words live

theorem Invocation.complete_path {base : Addr} (call : Invocation base) :
    ∃ events, LinkedRun base call.cpu events (returned call.cpu) := by
  obtain ⟨_, body, _, pc, _, _⟩ := call.final_native_call
  have awake : (runDecoded release (afterFinalMultiply call.cpu)).status = .Running := call.return_facts.1.status
  obtain ⟨_, exitPath⟩ := replay_entry_fragment (off := 192) sites.2.2.2.2.2.2.2.2 pc
    (body.keeps_code (call.code .entry)) awake
  exact ⟨_, body.append exitPath⟩

end Crypto.Ed25519.ScalarReduce.ARM64
