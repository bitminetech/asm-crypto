import Proofs.Ed25519PointDouble.ARM64Execution

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay leave_caller releaseLocals checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs savedRegister frameMem writeWords_word)
open Crypto.Ed25519.PointEncode.ARM64 (slice)

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def returned (s : State) : State := runDecoded returnCode s

theorem saveAreaBase (s : State) : (saveArea s).base = s.sp - 96#64 := by
  change s.sp - 544#64 + 448#64 = s.sp - 96#64
  bv_omega

theorem releasedStack {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 14 s) :
    s.sp + 384#64 = (saveArea c.cpu).base := by
  rw [tail.stack, saveAreaBase]
  change c.cpu.sp - 480#64 + 384#64 = c.cpu.sp - 96#64
  bv_omega

theorem returnGrants {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 14 s) :
    (((s.sp + 384#64) &&& 15#64) == 0#64) = true ∧
      ∀ i : Fin 12, s.mem.canRead (s.sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  refine ⟨?_, ?_⟩
  · rw [releasedStack tail, saveAreaBase, BitVec.sub_eq_add_neg]
    exact beq_iff_eq.mpr (addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide))
  · intro i
    rw [releasedStack tail]
    apply caller_region_read s.mem (saveArea c.cpu) (saveValid c)
      (fun p hp => tail.stackRead p (saveStack c p hp))
    change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega

theorem returnExact {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 14 s) :
    returned s = restoreState (releaseLocals s 384#12) 96#64 :=
  leave_caller s 384#12 (returnGrants tail).1 (returnGrants tail).2

theorem returnReplay {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 14 s) :
    ∃ events, LinkedExecution (image base) s events (returned s) ∧ events.length = 8 ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents returnCode s := by
  have pc : s.pc = base + 360#64 := tail.pc
  have awake : (returned s).status = .Running := by
    rw [returnExact tail]
    exact tail.live
  obtain ⟨events, run⟩ := fragment_replay return_decodes pc tail.text awake
  exact ⟨events, replay_linked (routine := none) run (checkStraightLine_permitted return_decodes),
    by rw [run.event_count]; rfl, run.decoded_events⟩

theorem returnRegisters {base : Word} {c : Invocation base} {s : State} (tail : AtIndex c 14 s)
    (zero : s.readReg64 .x0 = 0#64) :
    let out := returned s
    out.pc = c.cpu.readReg64 .lr ∧ out.status = .Running ∧ out.sp = c.cpu.sp ∧
      out.readReg64 .x0 = 0#64 ∧ out.mem = s.mem ∧
      ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val) := by
  let restored := releaseLocals s 384#12
  have savedSP : restored.sp = (saveArea c.cpu).base := releasedStack tail
  have recalled (i : Fin 12) :
      restored.mem.read64 (restored.sp + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val) := by
    rw [savedSP]
    change s.mem.read64 _ = _
    have keep : s.mem.read64 ((saveArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 ((saveArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have inSave := caller_region_contains_offset (saveArea c.cpu) (saveValid c)
        (8 * i.val + j.val) (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
      exact tail.saved _ inSave
    rw [keep, saveAreaBase, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  rw [returnExact tail]
  have sp : (restoreState restored 96#64).sp = c.cpu.sp := by
    change restored.sp + 96#64 = _
    rw [savedSP, saveAreaBase]
    bv_omega
  refine ⟨?_, tail.live, sp, ?_, rfl, ?_⟩
  · exact recalled ⟨1, by decide⟩
  · change (restoreState restored 96#64).readReg64 .x0 = _
    have untouched : (restoreState restored 96#64).readReg64 .x0 = s.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState, restoreRegs, releaseLocals, Arm64.Reg.lr,
        Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
        Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
      rfl
    exact untouched.trans zero
  · intro i
    rw [Crypto.HMACSHA256.ARM64.restored_register]
    exact recalled i

end Crypto.Ed25519.PointDouble.ARM64
