import Proofs.BlsFpPow.RISCVStandardLinked

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (ScheduledExecution loaded)
open Crypto.Keccak256 (byteLength)

private abbrev productBytes := Crypto.BlsFpMul.Standard.riscvInstructions
private abbrev productCode := Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode

structure CodeHeld (base : Addr) (P : Addr → Prop) : Prop where
  wrapper : ∀ i < byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2, P (base + BitVec.ofNat 64 i)
  product : ∀ i < byteLength productBytes + 2, P (calleeBase base + BitVec.ofNat 64 i)

theorem Invocation.code_held {base : Addr} (c : Invocation base) : CodeHeld base (scope base c.cpu).protected := by
  constructor
  · intro i h
    exact .inl (.inl (caller_region_contains_offset (wrapperArea base) c.wrapperPlacement.window.noWrap i h))
  · intro i h
    exact .inl (.inr (.inl (caller_region_contains_offset (childArea base) c.childPlacement.window.noWrap i h)))

inductive Scheduled (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | done (tick : Nat) (s : CPU) : Scheduled base env tick s [] s
  | wrapper {tick : Nat} {s mid out : CPU} {head tail : List (List Access)}
      (front : WrapperSchedule base env tick s head mid)
      (rest : Scheduled base env (tick + head.length) mid tail out) :
      Scheduled base env tick s (head ++ tail) out
  | product {tick : Nat} {s mid out : CPU} {head tail : List (List Access)}
      (image : loaded productBytes (calleeBase base) s)
      (place : ChunkCodePlacement productBytes (calleeBase base) s.mem)
      (front : ScheduledExecution productBytes (calleeBase base) env tick s productCode head mid)
      (rest : Scheduled base env (tick + head.length) mid tail out) :
      Scheduled base env tick s (head ++ tail) out

private theorem agrees_product {base : Addr} {P : Addr → Prop} {s t : CPU}
    (held : CodeHeld base P) (agreement : BorrowAgreement P s t)
    (image : loaded productBytes (calleeBase base) s)
    (place : ChunkCodePlacement productBytes (calleeBase base) s.mem) :
    loaded productBytes (calleeBase base) t ∧ ChunkCodePlacement productBytes (calleeBase base) t.mem := by
  refine ⟨?_, ⟨place.window, ?_, place.packed⟩⟩
  · intro i h
    have same := agreement.memory _ (held.product i (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (image i h)
  · exact (canExec_cells_eq _ _ _ _ (fun i h => agreement.memory _ (held.product i h))).symm.trans place.executable

theorem Native.schedule {base : Addr} {scope : BorrowScope} {s out : CPU} {events : List (List Access)}
    (path : Native base s events out) (env : MemorySchedule scope.protected) (held : CodeHeld base scope.protected)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat) (actual : CPU)
    (agrees : BorrowAgreement scope.protected s actual) :
    ∃ final, Scheduled base env tick actual events final ∧ BorrowAgreement scope.protected out final := by
  induction path generalizing actual tick with
  | done => exact ⟨actual, .done tick actual, agrees⟩
  | @wrapper s mid out head tail serial _ ih =>
    obtain ⟨t, headScheduled, same⟩ := serial.scheduled env held.wrapper
      (fun e h a aIn => within_scope (rights e (List.mem_append_left _ h) a aIn)) tick actual agrees
    obtain ⟨earlier, remaining, matchFinal⟩ := ih (fun e h => rights e (List.mem_append_right _ h)) (tick + head.length) t same
    exact ⟨earlier, .wrapper headScheduled remaining, matchFinal⟩
  | @product s mid out head tail image place replay _ ih =>
    have code := agrees_product held agrees image place
    obtain ⟨t, headScheduled, same⟩ := replay.scheduled env tick agrees
      (fun e h a aIn => within_scope (rights e (List.mem_append_left _ h) a aIn))
      (fun i h => held.product i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
    obtain ⟨earlier, remaining, matchFinal⟩ := ih (fun e h => rights e (List.mem_append_right _ h)) (tick + head.length) t same
    exact ⟨earlier, .product code.1 code.2 headScheduled remaining, matchFinal⟩

end Crypto.BlsFpPow.RISCV64.Standard
