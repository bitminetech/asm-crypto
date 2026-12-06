import Proofs.Ed25519ScalarReduce.X86Result
import Proofs.Ed25519ScalarMul.X86Trace

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataGrants)
open Crypto.X86_64.LocalReplay (checkFragment fragment_replay loaded observe)
open Crypto.X86_64 (Event)

theorem Invocation.entry_observed {base : Val} (call : Invocation base) {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment image off ops = true) (cursor : s.rip = base + BitVec.ofNat 64 off)
    (imageLoaded : loaded image base s) (data : DataGrants call.authority ops s)
    (live : (execute ops s).ms = none) :
    LinkedRun base call.authority s (observe ops s) (execute ops s) := by
  have setup := call.code_rights .entry
  have rights : Crypto.Poly1305.X86_64.CodeAuthority image base call.authority := ⟨setup.code, setup.separate⟩
  obtain ⟨events, replay⟩ := fragment_replay checked cursor imageLoaded rights data live
  exact replay.observes ▸ lift_entry replay

theorem multiply_observed {base : Val} {parent : Authority}
    (c : ScalarMul.X86_64.Invocation (Text.multiply.address base))
    (bounded : c.authority = childAuthority parent (ScalarMul.X86_64.callScope (Text.multiply.address base) c.cpu)) :
    LinkedRun base parent c.cpu (observe ScalarMul.X86_64.code c.cpu) (execute ScalarMul.X86_64.code c.cpu) := by
  obtain ⟨_, result, _⟩ := ScalarMul.X86_64.native_result c
  have cursor : c.cpu.rip = Text.multiply.address base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := fragment_replay ScalarMul.X86_64.image_checked cursor c.code c.codeRights
    (ScalarMul.X86_64.nativeGrants c) result.live
  have linked := lift_multiply (base := base) replay
  rw [bounded] at linked
  exact replay.observes ▸ widen_linked linked

theorem addition_observes {s out : Cpu} {a : Authority} {bytes : List (Array UInt8)}
    {base : Val} {ops : List Instr} {events : List Event}
    (replay : Crypto.P256.ModAdd.X86_64.Replay bytes base a s ops events out) :
    events = observe ops s := by
  induction replay with
  | nil => rfl
  | @step s _ op _ _ _ _ _ legal observed _ _ ih =>
    have recognized := observes_local (s := s) (.base legal)
    rw [Crypto.Kzg.FrMul.X86_64.base_accesses _ _ legal] at recognized
    simp only [Crypto.Kzg.FrMul.X86_64.observe, ← observes_local (.base legal), recognized,
      observed, Option.getD_some, ← ih]

set_option maxRecDepth 12288 in
theorem addition_local {base : Val}
    (c : Crypto.P256.ModAdd.X86_64.Invocation Text.addition.bytes 136 (Text.addition.address base)) :
    ∃ events, Crypto.P256.ModAdd.X86_64.Replay Text.addition.bytes (Text.addition.address base) c.authority c.cpu
      Crypto.P256.ModAdd.X86_64.code events (execute Crypto.P256.ModAdd.X86_64.code c.cpu) := by
  have ready := Crypto.P256.ModAdd.X86_64.serial_effect c.cpu c.live
    (fun j => c.outside _ c.modulus.extent c.resultModulus j (Nat.lt_of_lt_of_le j.isLt c.modulusLength))
    (fun j => c.outside _ c.link.extent c.resultLink j j.isLt) c.returnCanonical
  have cursor : c.cpu.rip = Text.addition.address base + BitVec.ofNat 64 0 := by simpa using c.pc
  exact Crypto.P256.ModAdd.X86_64.fragment_replay
    Crypto.P256.ModAdd.X86_64.image_checked cursor c.image c.codeAuthority
    (Crypto.P256.ModAdd.X86_64.data_grants c.windows Crypto.P256.ModAdd.X86_64.operands_checked ready.2.1) ready.2.1

set_option maxRecDepth 12288 in
theorem addition_observed {base : Val} {parent : Authority}
    (c : Crypto.P256.ModAdd.X86_64.Invocation Text.addition.bytes 136 (Text.addition.address base))
    (bounded : c.authority = childAuthority parent
      (Crypto.P256.ModAdd.X86_64.scopeAt Text.addition.bytes 136 (Text.addition.address base) c.cpu)) :
    LinkedRun base parent c.cpu (observe Crypto.P256.ModAdd.X86_64.code c.cpu)
      (execute Crypto.P256.ModAdd.X86_64.code c.cpu) := by
  obtain ⟨events, replay⟩ := addition_local c
  have linked := lift_addition (base := base) replay
  rw [bounded] at linked
  exact addition_observes replay ▸ widen_linked linked

end Crypto.Ed25519.ScalarReduce.X86_64
