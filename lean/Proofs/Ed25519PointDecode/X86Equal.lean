import Proofs.Ed25519PointDecode.X86Scheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess savedReg platformState)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.HMACSHA256 (BorrowedNative)
open PointEncode (Encoding)
open EthLib.Base.ByteOrder (ofLE)

structure Call (base : Val) where
  entry : Caller base
  literals : LiteralContract entry

structure Decoded (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = SavedLink s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  status : out.regs.get .rax = if (decodeCalls (inputBytes s)).isSome then 0#64 else 5#64
  point : ∀ x y z t, decodeCalls (inputBytes s) = some (x, y, z, t) →
    fieldAt out (s.regs.get .rsi) = x ∧
    fieldAt out (s.regs.get .rsi + 32#64) = y ∧
    fieldAt out (s.regs.get .rsi + 64#64) = z ∧
    fieldAt out (s.regs.get .rsi + 96#64) = t

open Crypto.Ed25519.PointDecode (decodeCalls)

def Result {base : Val} (c : Call base) (out : Cpu) : Prop :=
  Decoded c.entry.cpu out ∧
  (∀ p, (Borrowed base c.entry.cpu).protected p → ¬(storage c.entry.cpu).Contains p →
    ((decodeCalls (inputBytes c.entry.cpu)).isNone ∨ ¬(callerOutput c.entry.cpu).Contains p) →
      out.mem.read p = c.entry.cpu.mem.read p) ∧
  (decodeCalls (inputBytes c.entry.cpu)).map (fun p => (ofLE p.1, ofLE p.2.1)) =
    reference (inputBytes c.entry.cpu)

attribute [local irreducible] decodeCalls decoderResult originalOrdinate PointDecode.one PointDecode.mul fieldAt in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem ScheduledDecode.result {base : Val} {c : Call base} {env : Environment (Borrowed base c.entry.cpu)}
    {tick : Nat} {events : List Event} {out : Cpu} (run : ScheduledDecode c.entry env tick events out) :
    Result c out := by
  refine ⟨⟨run.live, run.pc, run.stack, run.saved, run.platform, ?_, ?_⟩, ?_, decodeCalls_value _⟩
  · rw [← run.reference]
    cases result : decoderResult c.entry.cpu <;> simpa only [result, expectedStatus, Option.map_none,
      Option.map_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, if_false, if_true] using run.status
  · intro x y z t eq
    rw [← run.reference] at eq
    cases result : decoderResult c.entry.cpu with
    | none => rw [result] at eq; cases eq
    | some a =>
      rw [result, Option.map_some] at eq
      have coords := Option.some.inj eq
      obtain ⟨vx, vy, vz, vt⟩ := run.output a result
      exact ⟨vx.trans (congrArg Prod.fst coords), vy.trans (congrArg (fun p => p.2.1) coords),
        vz.trans (congrArg (fun p => p.2.2.1) coords), vt.trans (congrArg (fun p => p.2.2.2) coords)⟩
  · intro p held stack guard
    apply run.frame p held stack
    rw [← run.reference] at guard
    cases result : decoderResult c.entry.cpu <;> simpa only [result, Option.map_none, Option.map_some,
      Option.isNone_none, Option.isNone_some] using guard

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (Borrowed base c.entry.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => Borrowed base c.entry.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} c env seen out => ScheduledPath base c.entry.auth env 0 c.entry.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    ScheduledPath base c.entry.auth env 0 c.entry.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic c d := SamePublic c.entry d.entry

namespace crypto_ed25519_point_decode

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, run⟩ := c.entry.decodeFromOriginal c.literals env 0
    exact ⟨out, events, run.path, run.bound, run.result,
      fun e seen a member => (List.mem_singleton.mp member).symm ▸ run.owned e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ :=
      c.entry.pairedPublic d.entry same c.literals d.literals envC envD 0 0
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC.path, rfl⟩, ⟨runD.path, rfl⟩⟩

end crypto_ed25519_point_decode
end Crypto.Ed25519.PointDecode.X86_64
