import Proofs.KzgCellChallenge.ARMEnough
import Proofs.KzgCellChallenge.ARMSchedule
import Proofs.KzgCellChallenge.ARMTranscriptTrace
import Proofs.KzgCellChallenge.ARMBound
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode)

structure Trace {image : Image} {base : Word} (c : Invocation image base)
    (events : List InstructionObservation) : Prop where
  phases : ∃ transcript hashed before head sha args digest,
    ∃ h : HashPath c transcript hashed head sha,
      BeforeReturn h before args digest ∧
        events = (((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before

theorem trace_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {xs ys : List InstructionObservation}
    (left : Trace a xs) (right : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, hA, dA, x⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, hB, dB, y⟩ := right.phases
  rw [x, y, hash_preparation_public same hA hB, hash_public same hA hB]
  obtain ⟨args, body⟩ := digest_public same dA dB
  rw [args, body, return_public same dA dB]


open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped restore_linked_path)
open Crypto.Kzg.Challenge.ARM64.Digest (readLimbs_view)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

variable {image : Image} {base : Word}

noncomputable def Enough.head (c : Enough image base) := initialEvents c.start
noncomputable def Enough.bound (c : Enough image base) :=
  21 + instructionBound image (base + 64#64) c.body.cpu c.args

abbrev Enough.Environment (c : Enough image base) :=
  BorrowEnvironment c.body.scope (fun _ => True)

def Enough.Execution (c : Enough image base) (env : c.Environment) (fpcr : BitVec 32)
    (events : List InstructionObservation) (out : Crypto.ARM64.CallFrame.State) : Prop :=
  ∃ first head sha tail middle, events = c.head ++ ((head ++ sha) ++ tail) ∧
    FramedSchedule (programs image base) env modelStep (modelEnvironment env)
      0 ⟨c.cpu, fpcr⟩ c.head ⟨first, fpcr⟩ ∧
    Started image (base + 64#64) env c.head.length fpcr first head sha middle ∧
    FramedSchedule (programs image base) env modelStep (modelEnvironment env)
      (c.head.length + head.length + sha.length) ⟨middle, fpcr⟩ tail out

structure Enough.Result (c : Enough image base) (out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  sufficient : scratchBytes c.args.commitments.size c.args.entries.size ≤ c.extent
  value : encode (readLimbs out.mem (c.cpu.readReg64 .x2)) =
    EthLib.Base.ByteOrder.toLE 32 ((ethLibChallenge c.args.commitments c.args.entries).val *
      2 ^ 256 % Crypto.Kzg.FrSub.modulus)
  returned : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running
  abi : ProfileABI image c.cpu out
  frame : ∀ p, c.body.scope.protected p → ¬c.body.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem final_result (c : Enough image base) {out : State}
    (result : ARM64.Result c.body (view c.body.scope out))
    (frame : ∀ p, c.body.scope.protected p → ¬c.body.scope.exclusive p →
      out.mem.cells p = c.cpu.mem.cells p) : c.Result out := by
  have kept := normalized_regs c.start
  have regs : nonvolatile c.body.cpu = nonvolatile c.cpu := by
    funext i
    exact kept.regs _ ((by decide +kernel :
      ∀ j : Fin 13, Crypto.AES128CTR.ARM64.nativeSaved (BitVec.ofNat 5 (18 + j.val)).toNat = true) i)
  have abi := result.abi
  refine ⟨result.success, c.sufficient, ?_, result.returned.trans c.regs.2.2.2.1,
    result.live, ⟨abi.nonvolatile.trans regs, abi.stack,
      abi.vectors.trans (vector_registers kept.vectors), fun slow => (abi.scalar slow).trans kept.vectors,
      abi.fpsr.trans kept.fpsr, abi.threadPointer.trans kept.threadPointer⟩, frame⟩
  have bytes := result.value
  simp only [Crypto.BlsFp12Mul.ARM64.view_mem, readLimbs_view] at bytes
  rw [show c.body.cpu.readReg64 .x0 = _ from c.regs.1] at bytes
  exact bytes.trans (ethLib_bytes _ _)

set_option maxHeartbeats 3200000 in
theorem Enough.execute (c : Enough image base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, Trace c.body events ∧ c.Execution env fpcr (c.head ++ events) ⟨out, fpcr⟩ ∧
      (c.head ++ events).length ≤ c.bound ∧ c.Result out ∧
      ∀ e ∈ c.head ++ events, CallAccess c.body.scope (observedAccessEvent e) := by
  have seen : c.start = view c.body.scope c.cpu := by rw [c.borrow]; rfl
  have gate := c.front.linked
  have grants := view_scoped c.body.scope c.cpu.mem
  have access : ∀ e ∈ c.head, CallAccess c.body.scope (observedAccessEvent e) := by
    have g : Crypto.HMACSHA256.ARM64.ScopedPermissions c.body.scope c.start.mem := by
      rw [seen]; exact grants
    exact gate.borrowed_accesses g
  obtain ⟨origin, entered, proj, initialFrame⟩ := restore_linked_path gate c.cpu seen
  obtain ⟨first, gateRun, reg0, mem0⟩ := entered.scheduled_owned env access 0 c.cpu rfl (fun _ _ => rfl)
  have accepted : framed c.body.cpu = view c.body.scope origin := c.passed.trans proj
  obtain ⟨transcript, hashed, head, sha, serialHash, liveHash, hash, visible, outsideHash,
    start, regs, memory, headAccess⟩ := schedule_head c.body origin first reg0 mem0 accepted
      (entered.keeps_code (c.load .sha)) env fpcr c.head.length
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, result⟩ := finish_run returned
  have tailAccess := path.borrowed_accesses hash.call.rights
  obtain ⟨serial, ran, exactView, outsideTail⟩ := restore_linked_path path serialHash visible
  obtain ⟨out, scheduled, cpu, cells⟩ := ran.scheduled_owned env tailAccess
    (c.head.length + head.length + sha.length) liveHash regs memory
  have cpu' : CPUProjection small = CPUProjection (view c.body.scope out) := by
    rw [exactView]; exact cpu
  have cells' : SameCellsOn c.body.scope.protected small.mem (view c.body.scope out).mem := by
    rw [exactView]
    intro p hp
    exact congrArg (Option.map fun (perm, byte) =>
      (Crypto.BlsFp6Mul.RISCV64.restrictPerm c.body.scope p perm, byte)) (cells p hp)
  have final := final_result c (transport_result cpu' cells' result) (fun p held outside =>
    (cells p held).symm.trans ((outsideTail p outside).trans
      ((outsideHash p outside).trans (initialFrame p outside))))
  refine ⟨out, (((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before,
    ⟨transcript, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    ⟨first, head, sha, _, liveHash, ?_, lift_schedule gateRun fpcr, start, lift_schedule scheduled fpcr⟩,
    ?_, final, ?_⟩
  · simp only [List.append_assoc]
  · rw [List.length_append, Enough.head, initial_count]
    exact Nat.add_le_add_left (whole_trace_count returned) _
  · intro e hit
    rcases List.mem_append.mp hit with early | later
    · exact access e early
    rw [List.append_assoc (head ++ sha ++ args), List.append_assoc (head ++ sha)] at later
    rcases List.mem_append.mp later with startEvent | tailEvent
    · exact headAccess e startEvent
    · rw [← List.append_assoc] at tailEvent
      exact tailAccess e tailEvent

#print axioms Enough.execute
end Crypto.Kzg.CellChallenge.ARM64.Qualified
