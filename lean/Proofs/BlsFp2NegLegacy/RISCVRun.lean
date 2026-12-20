import Proofs.BlsFp2NegLegacy.RISCVPath

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Crypto.BlsFp2NegLegacy.RISCV64

open Crypto.RISCV64 (CPU Access Addr reg_put)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp2Add.RISCV64 (no_windows)
open Crypto.BlsFp2MulNr.RISCV64 (temporary input output)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (entry_grants genericCode checked_image)

def phaseEvents (high : Bool) (u : CPU) :=
  observations (setupCopy high) u ++ loopObservations (atCopy high u) 6 ++
    observations (setupCall high) (runCopy (atCopy high u) 6) ++
    observations [call (site high)] (prepared high u) ++ observations genericCode (invoke high u)

def observation (s : CPU) :=
  observations enter s ++ phaseEvents false (entered s) ++ phaseEvents true (returned false (entered s)) ++
    observations ((callerLeave 48).map Op.core) (finished s)

theorem invoke_state {s u : CPU} {high : Bool} (r : Ready s high u) :
    (invoke high u).pc = callee s.pc ∧
    (invoke high u).reg 10#5 = temporary s ∧
    (invoke high u).reg 11#5 = output s + offset high ∧
    (invoke high u).reg 2#5 = temporary s ∧
    (invoke high u).reg 1#5 = s.pc + BitVec.ofNat 64 (jumpOffset high + 4) ∧
    (prepared high u).pc = s.pc + BitVec.ofNat 64 (jumpOffset high) := by
  obtain ⟨other, h⟩ := r.args
  have prep := prepare_effect high u h.scratch h.input h.separate
  have pc : (prepared high u).pc = s.pc + BitVec.ofNat 64 (jumpOffset high) := by
    rw [prep.pc, h.pc, BitVec.add_assoc]
    cases high <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, pc⟩
  · change (prepared high u).pc + BitVec.ofInt 64 (riscvReferenceDelta - site high) = _
    rw [pc, BitVec.add_assoc]
    cases high <;> rfl
  · rw [dispatch_reg _ _ _ (by decide), prep.input, r.sp]
  · rw [dispatch_reg _ _ _ (by decide), prep.output, r.dst]
  · rw [dispatch_reg _ _ _ (by decide), prep.stack, r.sp]
  · change ((prepared high u).put 1#5 ((prepared high u).pc + 4#64)).reg 1#5 = _
    rw [reg_put, if_neg (by decide), if_pos rfl, pc, BitVec.add_assoc, BitVec.ofNat_add]

attribute [local irreducible] entered returned invoke prepared atCopy finished

theorem phase_path {s u : CPU} {high : Bool} (r : Ready s high u)
    (places : Placed s u) (allowed : Permissions s u) :
    Path s u (phaseEvents high u) (returned high u) := by
  obtain ⟨other, h⟩ := r.args
  obtain ⟨setup, args, jump, alloc, registers, branch⟩ := phase_checks high
  have pc : u.pc = s.pc + BitVec.ofNat 64 (phaseOffset high) := by cases high <;> exact h.pc
  have head : Path s u (observations (setupCopy high) u) (atCopy high u) := by
    rw [atCopy]; exact Path.one places .wrapper setup pc (no_windows alloc)
  have ready := copy_ready r
  have copied := copy_path ready (head.keeps_placed places) (head.keeps_permissions allowed) 6 (by decide)
  have copyPC : (runCopy (atCopy high u) 6).pc = s.pc + BitVec.ofNat 64 (copyOffset high + 18) := by
    rw [(iteration ready 6 (by decide)).pc, if_pos rfl, ready.cursor, BitVec.add_assoc, BitVec.ofNat_add]
  have through := head.append copied
  have next := Path.one (through.keeps_placed places) .wrapper args copyPC (no_windows registers)
  have start := through.append next
  rw [show runDecoded (setupCall high) (runCopy (atCopy high u) 6) = prepared high u by
    rw [prepared, atCopy]] at start
  obtain ⟨addr, src, dst, _, _, jumpPC⟩ := invoke_state r
  have dispatch := Path.one (start.keeps_placed places) .wrapper jump jumpPC (no_windows branch)
  have throughCall := start.append dispatch
  rw [show runDecoded [call (site high)] (prepared high u) = invoke high u by rw [invoke]; rfl] at throughCall
  have rights := throughCall.keeps_permissions allowed
  have leafPC : (invoke high u).pc = Image.coefficient.addr s + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact addr
  unfold phaseEvents
  rw [returned]
  apply throughCall.append
  apply Path.one (throughCall.keeps_placed places) .coefficient checked_image leafPC
  apply entry_grants
  constructor
  · intro off aligned fit
    rw [src]
    exact rights.stackRead off aligned (by change off + 8 ≤ 160; omega)
  · intro off aligned fit
    rw [addr]
    exact rights.table off aligned fit
  · intro off aligned fit
    rw [dst]
    cases high
    · rw [show offset false = 0#64 from rfl, BitVec.add_zero]
      exact rights.result off aligned (by change off + 8 ≤ 96; omega)
    · rw [show offset true = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.result _ (by omega) (by change 48 + off + 8 ≤ 96; omega)

theorem run (s : CPU) (b : Boundary s) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observation s) (complete s) := by
  obtain ⟨lower, upper, cursor⟩ := stages s b
  have start := start_path s placed allowed
  have first := start.append (phase_path lower (start.keeps_placed placed) (start.keeps_permissions allowed))
  have both := first.append (phase_path upper (first.keeps_placed placed) (first.keeps_permissions allowed))
  rw [← finished] at both
  have rights := both.keeps_permissions allowed
  have windows : SizedWindows 160 [2] [] (finished s) := by
    refine ⟨?_, by simp⟩
    intro r member off aligned room
    have one : r = 2#5 := by simpa using member
    subst r
    rw [(body s b).stack]
    exact rights.stackRead off aligned room
  have restored := Path.one (both.keeps_placed placed) .wrapper layout.2.2.1 cursor
    (sized_phase_grants windows access_checks.2.2.1)
  have retPC : (runDecoded loads (finished s)).pc = s.pc + 126#64 := by
    rw [linear_run_pc loads _ (by decide +kernel), cursor, BitVec.add_assoc]
    rfl
  have tail := Path.one (restored.keeps_placed (both.keeps_placed placed)) .wrapper
    layout.2.2.2 retPC (no_windows access_checks.2.2.2)
  unfold complete observation
  rw [show (callerLeave 48).map Op.core = loads ++ finish by decide +kernel,
    run_append, observations_append]
  exact both.append (restored.append tail)

end Crypto.BlsFp2NegLegacy.RISCV64
