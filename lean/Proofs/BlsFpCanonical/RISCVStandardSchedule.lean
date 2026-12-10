import Proofs.BlsFpCanonical.RISCVStandardPath
import Proofs.RISCV64.Generated.SailBlsFpCanonicalStandardDecode
import Proofs.Poly1305.RISCV64AeadSailSchedule

namespace Crypto.BlsFpCanonical.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.BlsFpCanonical.Standard
open Crypto.RISCV64 (Addr Access CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution decodeChunk)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.Keccak256 (byteLength)
open LeanRV64D

abbrev EndState := CPU × Machine

def SailExecution {base : Addr} (c : Invocation base) (env : c.Environment)
    (seen : List (List Access)) (out : EndState) : Prop :=
  OpSchedule polyInstruction Op.width Op.step Op.accesses env.schedule 0 env.machine c.cpu seen out.2 out.1 ∧
    StateAgrees out.2 out.1 ∧ SystemRegistersAgree env.machine out.2

theorem permission_frame {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay bytes base s ops events t)
    {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) : ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact permissions
  | step _ _ _ ih => exact ih (permissions.preserved (Op.permissions _ _))

theorem Path.allowed {base : Addr} {c : Invocation base} {a b d : List (List Access)}
    (path : Path c a b d) (permitted : ScopedPermissions (scope base c.cpu) c.cpu.mem) : ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  intro e found access member
  have inFirst := permitted
  have inSecond := permission_frame path.wrapper inFirst
  have inThird := permission_frame path.inner inSecond
  rcases List.mem_append.mp found with early | late
  · rcases List.mem_append.mp early with first | middle
    · exact path.wrapper.borrowed_accesses inFirst e first access member
    · exact path.inner.borrowed_accesses inSecond e middle access member
  · exact path.tail.borrowed_accesses inThird e late access member

theorem wrapper_valid : (riscvInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem wrapper_certificate (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions m i := by
  apply blsfpcanonicalstandardDecodeAtStarts m profile
  rw [← Option.some.inj blsfpcanonicalstandardDecodeStartsComplete]
  exact List.mem_range.mpr inside

theorem code_frame {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution bytes base env tick s ops events out) :
    ScheduledCodeFrame env tick s out := by
  induction run with
  | nil => exact .nil _ _
  | step _ grants _ ih =>
    refine .step (Op.permissions _ _) ?_ ih
    intro p executable
    exact Op.protected_cell _ _ p grants (by simp [executable])

theorem Path.scheduled {base : Addr} {c : Invocation base} {early body suffix : List (List Access)}
    (path : Path c early body suffix) (env : c.Environment)
    (permitted : ScopedPermissions (scope base c.cpu) c.cpu.mem) :
    ∃ out, SailExecution c env (early ++ body ++ suffix) out ∧
      BorrowAgreement (scope base c.cpu).protected (finished c.cpu) out.1 := by
  have a (e) (h : e ∈ early) := path.allowed permitted e (List.mem_append_left _ (List.mem_append_left _ h))
  have b (e) (h : e ∈ body) := path.allowed permitted e (List.mem_append_left _ (List.mem_append_right _ h))
  have d (e) (h : e ∈ suffix) := path.allowed permitted e (List.mem_append_right _ h)
  have owned (i : Image) (j : Nat) (within : j < byteLength i.bytes) :=
    c.image_held i j (by omega)
  obtain ⟨s₁, first, e₁⟩ := path.wrapper.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he item here => within_scope (a e he item here)) (owned .canonical)
  obtain ⟨s₂, second, e₂⟩ := path.inner.scheduled env.schedule early.length e₁
    (fun e he item here => within_scope (b e he item here)) (owned .multiply)
  obtain ⟨s₃, third, e₃⟩ := path.tail.scheduled env.schedule (early.length + body.length) e₂
    (fun e he item here => within_scope (d e he item here)) (owned .canonical)
  let wrapper : ScheduledCode env.schedule riscvInstructions base c.cpu :=
    ⟨c.image .canonical, env.placement .canonical, owned .canonical, env.executable .canonical⟩
  let callee : ScheduledCode env.schedule Crypto.BlsFpMul.Standard.riscvInstructions (multiplyBase base) c.cpu :=
    ⟨c.image .multiply, env.placement .multiply, owned .multiply, env.executable .multiply⟩
  have atChild := (code_frame first).keep callee
  have atTail := (code_frame second).keep ((code_frame first).keep wrapper)
  have pre := first.placement wrapper.image wrapper.place wrapper.held wrapper.executable
    (fun e he access present kind => data_window_of_scope (a e he access present) env.ram kind)
  have body := second.placement atChild.image atChild.place atChild.held atChild.executable
    (fun e he access present kind => data_window_of_scope (b e he access present) env.ram kind)
  have post := third.placement atTail.image atTail.place atTail.held atTail.executable
    (fun e he access present kind => data_window_of_scope (d e he access present) env.ram kind)
  obtain ⟨m₁, nativeA, agreesA, systemA⟩ :=
    first.to_sail pre wrapper_valid wrapper_certificate env.board env.initial
  obtain ⟨m₂, nativeB, agreesB, systemB⟩ :=
    second.to_sail body Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate
      (env.board.of_system systemA) agreesA
  have previous := systemA.trans systemB
  obtain ⟨m₃, nativeC, agreesC, systemC⟩ :=
    third.to_sail post wrapper_valid wrapper_certificate (env.board.of_system previous) agreesB
  have front := nativeA.append (by simpa only [Nat.zero_add] using nativeB)
  have full := front.append (by simpa only [List.length_append, Nat.zero_add] using nativeC)
  exact ⟨(s₃,m₃), ⟨full, agreesC, previous.trans systemC⟩, e₃⟩

end Crypto.BlsFpCanonical.RISCV64.StandardCall
