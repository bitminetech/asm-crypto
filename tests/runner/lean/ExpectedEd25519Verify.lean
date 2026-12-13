import Proofs.Ed25519Verify

namespace ARMExpected

open Crypto.Baseline Crypto.Ed25519.Verify.ARM64
open Crypto.ARM64.Imported
open Crypto.SHA512Final.ARM64 (MachineState)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Ed25519.PointDecode.ARM64 (rawEncoding)
open Crypto.Reference.Ed25519VerifyRFC (reference)
open Arm64

example (profile : Crypto.Ed25519.Hash.ARM64.LinkProfile) :
    Stateless.Equal (ed25519_verify.requirements profile) := ed25519_verify.equal profile

example {profile base sa sb s t text} (a : EntryInput profile base sa s text)
    (b : EntryInput profile base sb t text) (same : SamePublic a b)
    (ea : BorrowEnvironment sa (fun _ => True)) (eb : BorrowEnvironment sb (fun _ => True))
    (pa pb : BitVec 32) (ta tb : Nat) :
    ∃ u v events, Schedule ea ta ⟨s, pa⟩ events ⟨u, pa⟩ ∧
      Schedule eb tb ⟨t, pb⟩ events ⟨v, pb⟩ ∧
      Outcome sa s u (reference (rawEncoding s) a.message.bytes (signatureR s) (signatureS s)) ∧
      Outcome sb t v (reference (rawEncoding t) b.message.bytes (signatureR t) (signatureS t)) ∧
      events.length ≤ instructionBound base s.sp a.message.bytes.size :=
  equal a b same ea eb ta tb pa pb

end ARMExpected

namespace X86Expected

open X86 Crypto.Baseline Crypto.Ed25519.Verify.X86_64
open Crypto.Ed25519.Sign.X86_64 (LinkProfile)
open Crypto.Ed25519.Verify.X86_64.Native (Schedule platformState)
open Crypto.Ed25519.PointDecode.X86_64 (inputBytes)
open Crypto.Reference.Ed25519VerifyRFC (reference)

example (profile : LinkProfile) : Stateless.Equal (ed25519_verify.requirements profile) :=
  ed25519_verify.equal profile

example {profile base scope s t} (a : EntryInput profile base scope s)
    (b : EntryInput profile base scope t) (same : SamePublic a b)
    (ea eb : Crypto.X86_64.Environment scope) :
    ∃ u v events, Schedule ea 0 s events u ∧ Schedule eb 0 t events v ∧
      Returned s u (reference (inputBytes s) a.message.bytes (signatureR s) (signatureS s)).status.toBitVec ∧
      Returned t v (reference (inputBytes t) b.message.bytes (signatureR t) (signatureS t)).status.toBitVec ∧
      u.mem.readSize .q (s.regs.get .rcx) = flagWord s
        (reference (inputBytes s) a.message.bytes (signatureR s) (signatureS s)) ∧
      v.mem.readSize .q (t.regs.get .rcx) = flagWord t
        (reference (inputBytes t) b.message.bytes (signatureR t) (signatureS t)) ∧
      platformState u = platformState s ∧ platformState v = platformState t ∧
      (∀ p, scope.protected p → ¬(flagRegion s).Contains p → ¬(frame s).Contains p → u.mem.read p = s.mem.read p) ∧
      (∀ p, scope.protected p → ¬(flagRegion t).Contains p → ¬(frame t).Contains p → v.mem.read p = t.mem.read p) ∧
      events.length ≤ instructionBound a.message.bytes.size :=
  by simpa only [expected] using equal a b same ea eb

end X86Expected

namespace RISCVExpected

open Crypto.Baseline Crypto.Ed25519.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run)
open Crypto.Reference.Ed25519VerifyRFC (reference)

example : Stateless.Equal ed25519_verify.requirements := ed25519_verify.equal

example {base scope s text} (a : EntryInput base scope s text)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ events next out, Progress (serialScope s) (stationary (serialScope s)) 0 m s events next out ∧
      SerialOutcome s out (reference (publicKeyBytes s) a.message.bytes (signatureR s) (signatureS s)) ∧
      events.length ≤ callBound a.message.bytes.size :=
  equal_serial a m board state

example {base} (a : Invocation base) (env : Environment a.scope) events (out : CPU × Machine)
    (claim : (verifyContract).scheduled a env events out) :
    Run env 0 a.machine a.root events out.2 out.1 ∧ StateAgrees out.2 out.1 ∧
      SystemRegistersAgree a.machine out.2 := claim

end RISCVExpected
