import Proofs.Ed25519PointDecode.RISCV64FullCall

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)

abbrev DecoderSchedule {scope : BorrowScope} :=
  @OpSchedule _ nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses scope.protected

attribute [local irreducible] decodeCalls in
set_option maxHeartbeats 2000000 in
theorem DecoderGeometry.pairedSchedules {base : Addr} {scope : BorrowScope} {s t : CPU}
    (c : DecoderGeometry base scope s) (pc : s.pc = base) (same : BorrowAgreement scope.protected s t)
    (left right : MemorySchedule scope.protected) (a b : Nat)
    (m n : Machine) (boardM : ScalarBoard m) (boardN : ScalarBoard n)
    (viewM : StateAgrees m s) (viewN : StateAgrees n t) :
    ∃ events leftMachine leftOut rightMachine rightOut,
      DecoderSchedule left a m s events leftMachine leftOut ∧
      DecoderSchedule right b n t events rightMachine rightOut ∧
      SystemRegistersAgree m leftMachine ∧ SystemRegistersAgree n rightMachine := by
  have decoded := c.decodeFromOriginal pc left a m boardM viewM
  have pair {events : List (List Access)} {next : Machine} {out : CPU}
      (run : DecoderSchedule left a m s events next out) (stable : SystemRegistersAgree m next)
      (serial : ∃ serial, BorrowedSailTrace scope.protected s events serial ∧ BorrowAgreement scope.protected serial out) :
      ∃ events leftMachine leftOut rightMachine rightOut,
        DecoderSchedule left a m s events leftMachine leftOut ∧
        DecoderSchedule right b n t events rightMachine rightOut ∧
        SystemRegistersAgree m leftMachine ∧ SystemRegistersAgree n rightMachine := by
    obtain ⟨terminal, path, _⟩ := serial
    obtain ⟨other, actual, scheduled, _, _, systems⟩ := path.schedule right b t same n boardN viewN
    exact ⟨events, next, out, other, actual, run, scheduled, stable, systems⟩
  cases result : decodeCalls (fieldAt s (s.reg 10#5)) with
  | none =>
    rw [result, NativeResult] at decoded
    obtain ⟨events, next, actual, run, _, stable, _, serial, _⟩ := decoded.scheduled
    exact pair run stable serial
  | some point =>
    obtain ⟨x, y, z, product⟩ := point
    rw [result, NativeResult] at decoded
    obtain ⟨events, next, actual, run, _, stable, _, serial, _⟩ := decoded.scheduled
    exact pair run stable serial

end Crypto.Ed25519.PointDecode.RISCV64
