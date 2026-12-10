import Proofs.BlsFpSignBit.RISCVStandardPath
import Proofs.BlsFpCanonical.RISCVStandardSchedule
import Proofs.RISCV64.Generated.SailBlsFpSignBitStandardDecode

namespace Crypto.BlsFpSignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.BlsFpSignBit.Standard
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Poly1305.RISCV64 (Op Replay decodeChunk)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (permission_frame code_frame)

private theorem wrapper_valid : (riscvInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

private theorem wrapper_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < riscvInstructions.length) : ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions m i := by
  apply blsfpsignbitstandardDecodeAtStarts m profile
  rw [← Option.some.inj blsfpsignbitstandardDecodeStartsComplete]
  exact List.mem_range.mpr inside

private theorem Image.valid (r : Image) :
    (r.bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  cases r with
  | wrapper => exact wrapper_valid
  | child child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_valid
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms

private theorem Image.certificate (r : Image) (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt polyInstruction decodeChunk r.bytes m i := by
  cases r with
  | wrapper => exact wrapper_certificate m i profile inside
  | child child =>
    cases child
    · exact Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_certificate m i profile inside
    · exact Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate m i profile inside

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu seen out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

private structure ScheduleState {base : Addr} (c : Invocation base) (env : c.Environment)
    (serial actual : CPU) (machine : Machine) : Prop where
  agrees : BorrowAgreement (scope base c.cpu).protected serial actual
  native : StateAgrees machine actual
  system : SystemRegistersAgree env.machine machine
  code : ∀ r : Image, ScheduledCode env.schedule r.bytes (r.address base) actual
  permissions : ScopedPermissions (scope base c.cpu) serial.mem

private theorem initial_state {base : Addr} (c : Invocation base) (env : c.Environment) :
    ScheduleState c env c.cpu c.cpu env.machine where
  agrees := BorrowAgreement.refl _ _
  native := env.initial
  system := fun _ _ => rfl
  code r := ⟨c.images r, env.placement r, fun i fit => c.image_held r i (by omega), env.executable r⟩
  permissions := c.permissions

private def Allowed {base : Addr} (c : Invocation base) (seen : List (List Access)) : Prop :=
  ∀ e ∈ seen, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access)

private theorem replay_piece {base : Addr} (c : Invocation base) (env : c.Environment) (r : Image)
    {before after actual : CPU} {machine : Machine} (start : ScheduleState c env before actual machine)
    {ops : List Op} {events : List (List Access)} (proof : Replay r.bytes (r.address base) before ops events after)
    (tick : Nat) :
    ∃ last m, OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule tick machine actual events m last ∧
      ScheduleState c env after last m ∧ Allowed c events := by
  have permitted := proof.borrowed_accesses start.permissions
  let code := start.code r
  obtain ⟨out, ran, held⟩ := proof.scheduled env.schedule tick start.agrees
    (fun e he access item => within_scope (permitted e he access item)) code.held
  have facts := ran.placement code.image code.place code.held code.executable
    (fun e he access item kind => data_window_of_scope (permitted e he access item) env.ram kind)
  obtain ⟨m, native, agrees, system⟩ :=
    ran.to_sail facts r.valid r.certificate (env.board.of_system start.system) start.native
  exact ⟨out, m, native, ⟨held, agrees, start.system.trans system,
    fun i => (code_frame ran).keep (start.code i), permission_frame proof start.permissions⟩, permitted⟩

def events (a b d e f : List (List Access)) := a ++ b ++ d ++ e ++ f

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5500000 in
theorem Path.scheduled {base : Addr} {c : Invocation base} {a b d e f : List (List Access)} (path : Path c a b d e f)
    (env : c.Environment) : ∃ out, SailExecution c env (events a b d e f) out ∧
      BorrowAgreement (scope base c.cpu).protected (finished c) out.1 ∧ Allowed c (events a b d e f) := by
  obtain ⟨s₁, m₁, n₁, q₁, allowA⟩ := replay_piece c env .wrapper (initial_state c env) path.start 0
  obtain ⟨s₂, m₂, n₂, q₂, allowB⟩ := replay_piece c env (.child .canonical) q₁ path.child.wrapper a.length
  obtain ⟨s₃, m₃, n₃, q₃, allowD⟩ := replay_piece c env (.child .multiply) q₂ path.child.inner (a.length + b.length)
  obtain ⟨s₄, m₄, n₄, q₄, allowE⟩ := replay_piece c env (.child .canonical) q₃ path.child.tail (a.length + b.length + d.length)
  obtain ⟨s₅, m₅, n₅, q₅, allowF⟩ := replay_piece c env .wrapper q₄ path.exit (a.length + b.length + d.length + e.length)
  have pair := n₁.append (by simpa only [Nat.zero_add] using n₂)
  have throughProduct := pair.append (by simpa only [List.length_append, Nat.zero_add] using n₃)
  have throughChild := throughProduct.append (by simpa only [List.length_append, Nat.zero_add] using n₄)
  have full := throughChild.append (by simpa only [List.length_append, Nat.zero_add] using n₅)
  refine ⟨(s₅,m₅), ⟨full, q₅.native, q₅.system⟩, q₅.agrees, ?_⟩
  intro trace present
  simp only [events, List.mem_append] at present
  rcases present with (((a' | b') | d') | e') | f'
  · exact allowA _ a'
  · exact allowB _ b'
  · exact allowD _ d'
  · exact allowE _ e'
  · exact allowF _ f'

end Crypto.BlsFpSignBit.RISCV64.StandardCall
