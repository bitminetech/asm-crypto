import Proofs.Ed25519PointDecode.RISCV64DecoderTrace

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (RAMWindow Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction BorrowedSailTrace)
open Crypto.Poly1305.RISCV64 (execute execute_perm callerLeave dataEvents)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)
open EthLib.Base.ByteOrder (toLE)

structure RejectedCall (base : Addr) (scope : BorrowScope) (env : MemorySchedule scope.protected)
    (tick : Nat) (m : Machine) (s : CPU) : Prop where
  scheduled : ∃ events next actual,
    OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m s events next actual ∧
    StateAgrees next actual ∧ SystemRegistersAgree m next ∧ events.length ≤ 23 * fieldStageBound + 384 ∧
    (∃ serial, BorrowedSailTrace scope.protected s events serial ∧ BorrowAgreement scope.protected serial actual) ∧
    actual.pc = s.reg 1#5 &&& ~~~(1#64) ∧ actual.reg 10#5 = 5#64 ∧ actual.reg 2#5 = s.reg 2#5 ∧
    (∀ i : Fin 13, actual.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register) ∧
    (∀ p, scope.protected p → ¬(storageArea s).Contains p → actual.mem.cells p = s.mem.cells p) ∧
    DecoderObservations base s events

theorem DecoderGeometry.rejectRange {base : Addr} {scope : BorrowScope} {s : CPU}
    (c : DecoderGeometry base scope s) (pc : s.pc = base)
    (outsideField : PointEncode.prime ≤ canonicalInteger s % 2^255)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    RejectedCall base scope env tick m s := by
  obtain ⟨events, next, actual, run, agrees, sys, count, serial, exit, status, sp, registers, memory, trace⟩ :=
    rangeRejectionFromOriginalSail (c.rangeInvocation pc) outsideField env tick m board view
  refine ⟨events, next, actual, run, agrees, sys, Nat.le_trans count (by omega), serial, exit, status, sp, registers, ?_, ?_⟩
  · intro p owned outside
    apply memory p owned
    intro hit
    apply outside
    rw [frameInStorage] at hit
    exact slice_inside c.stack.ram.noWrap (by change 272 + 464 ≤ 736; decide) (by decide) p hit
  · simpa only [DecoderObservations, if_pos outsideField] using trace

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
attribute [local irreducible] selectedRoot freeze candidateCalls afterPrefixParts in
theorem DecoderGeometry.rejectNonsquare {base : Addr} {scope : BorrowScope} {s : CPU}
    (c : DecoderGeometry base scope s) (pc : s.pc = base)
    (canonical : canonicalInteger s % 2^255 < PointEncode.prime)
    (rootChoice : selectedRoot (toLE 32 (canonicalInteger s % 2^255)) = none)
    (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m s) :
    RejectedCall base scope env tick m s := by
  obtain ⟨start, events, reaches, prior, ctx, site, sp, _, _, candidate, keeps, saved, observed⟩ := c.candidate pc canonical
  let selected := execute (selectRoot 32) start
  let first := execute firstCheck selected
  let second := execute secondCheck first
  have selSP : selected.reg 2#5 = (frameArea s).base := (selectRoot_effect start 32#64).2.2.1.trans sp
  have firstSP : first.reg 2#5 = (frameArea s).base := (firstCheck_effect selected).2.2.trans selSP
  have secondSP : second.reg 2#5 = (frameArea s).base := (secondCheck_effect first).2.2.trans firstSP
  have selRead p h := executeKeepsRead (selectRoot 32) start p 1 (reaches.keepsRead p 1 h)
  have firstRead p h := executeKeepsRead firstCheck selected p 1 (selRead p h)
  have secondRead p h := executeKeepsRead secondCheck first p 1 (firstRead p h)
  have secondPerm p : second.mem.perm p = s.mem.perm p :=
    (execute_perm secondCheck first p).trans ((execute_perm firstCheck selected p).trans
      ((execute_perm (selectRoot 32) start p).trans (reaches.permissions p)))
  have nonsquare : checkRoot (candidateCalls (toLE 32 (canonicalInteger s % 2^255))) = none := by
    have ref := selectedRoot_reference (toLE 32 (canonicalInteger s % 2^255))
    rw [rootChoice] at ref
    exact ref.symm
  obtain ⟨suffix, next, actual, run, agrees, sys, count, serial, exit, status, stack, registers, memory,
    tail, eq, trace⟩ :=
    nonsquareReturnSail reaches prior ctx site candidate nonsquare (c.firstData selRead selSP)
      (c.secondData firstRead firstSP) (c.rejectData secondPerm secondRead secondSP)
      c.frameRAM.noWrap sp saved env tick m board view
  refine ⟨suffix, next, actual, run, agrees, sys, count, serial, exit, status, stack, registers,
    (fun p owned outside => (memory p owned).trans (keeps p outside)), ?_⟩
  rw [DecoderObservations, if_neg (Nat.not_le_of_lt canonical)]
  exact ⟨events, tail, eq, observed, (afterPrefix_none rootChoice).symm ▸ trace⟩

end Crypto.Ed25519.PointDecode.RISCV64
