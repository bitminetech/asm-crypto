import Proofs.Ed25519PointEncode.RISCV64PowerSerial
import Proofs.Ed25519PointEncode.RISCV64Return
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.HMACSHA256.RISCV64 (frameSlot allPerm_eq_of_perm ScopedPermissions)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText)

theorem widenTrace {P Q : Addr → Prop} {s out : CPU} {events : List (List Access)}
    (take : BorrowedSailTrace P s events out) (covers : ∀ p, P p → Q p) :
    BorrowedSailTrace Q s events out := by
  induction take with
  | nil => exact .nil _
  | step h tail ih =>
    refine .step ⟨fun i fit => covers _ (h.code i fit), h.fetch, h.decoded, h.permitted, ?_, h.valid⟩ ih
    intro a seen i fit
    exact covers _ (h.within a seen i fit)

theorem traceArea {P : Addr → Prop} {s out : CPU} {events : List (List Access)}
    (path : BorrowedSailTrace P s events out) {base : Addr} {n : Nat} (area : ByteArea s base n) :
    ByteArea out base n := by
  refine ⟨area.ram, area.aligned, fun i hi => path.keepsRead _ _ (area.read i hi), ?_⟩
  intro i fit
  unfold Arm64.Memory.canWrite
  rw [allPerm_eq_of_perm path.permissions]
  exact area.write _ fit

theorem powerScope {base : Addr} (c : Invocation base) (p : Addr)
    (h : (Crypto.Ed25519.FePow.RISCV64.scope (powerBase base) (powerEntry c.cpu)).protected p) :
    (borrow base c.cpu).protected p := by
  obtain ⟨stack, output, input⟩ := powerAreasContained c p
  rcases h with ((code | mul | left | exp) | (work | dst))
  · exact .inl (.inr (.inl code))
  · exact .inl (.inr (.inr (.inl mul)))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (input left))))))
  · rw [powerExponentIdentity c] at exp
    exact .inl (.inr (.inr (.inr (.inr (.inl exp)))))
  · exact .inr (.inl (stack work))
  · exact .inr (.inl (output dst))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem powerReturnedTail {base : Addr} (c : Invocation base) {out : CPU} {events : List (List Access)}
    (ran : BorrowedSailTrace (borrow base c.cpu).protected (powerEntry c.cpu) events out)
    (stack : out.reg 2#5 = (powerEntry c.cpu).reg 2#5) (pc : out.pc = (powerEntry c.cpu).reg 1#5)
    (regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = (powerEntry c.cpu).reg (frameSlot i.val).register) :
    FieldTail c (multiplyStage true) out := by
  have ptr := powerArguments (saved c.cpu)
  have setup := saved_effect c.cpu
  refine ⟨pc.trans (powerEntryLink c), (powerText c c.multiply).native ran, (powerText c c.freeze).native ran,
    stack.trans (powerEntryStack c.cpu), ?_, ?_, traceArea ran (powerArea c c.stack),
    fun p present => ran.keepsRead p 1 (powerCanRead c (c.inputRead p present))⟩
  · exact (regs ⟨2, by decide⟩).trans (ptr.point.trans setup.2.2.2)
  · exact (regs ⟨1, by decide⟩).trans (ptr.destination.trans setup.2.2.1)

end Crypto.Ed25519.PointEncode.RISCV64
