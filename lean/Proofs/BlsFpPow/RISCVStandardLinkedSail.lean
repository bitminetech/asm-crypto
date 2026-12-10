import Proofs.BlsFpPow.RISCVStandardLinkedSchedule

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op project)

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq)
open Crypto.Keccak256 (byteLength)

abbrev WrapperSail {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule project Op.width Op.step Op.accesses env

abbrev ProductSail {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step
    Crypto.Poly1305.RISCV64.Op.accesses env

inductive SailPath {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | done (tick : Nat) (m : Machine) (s : CPU) : SailPath env tick m s [] m s
  | wrapper {tick : Nat} {first middle last : Machine} {s t out : CPU} {head tail : List (List Access)}
      (earlier : WrapperSail env tick first s head middle t)
      (later : SailPath env (tick + head.length) middle t tail last out) :
      SailPath env tick first s (head ++ tail) last out
  | product {tick : Nat} {first middle last : Machine} {s t out : CPU} {head tail : List (List Access)}
      (earlier : ProductSail env tick first s head middle t)
      (later : SailPath env (tick + head.length) middle t tail last out) :
      SailPath env tick first s (head ++ tail) last out

structure PositivePlacement (base : Addr) (scope : BorrowScope) where
  held : CodeHeld base scope.protected
  ram : ∀ p, scope.protected p → RAMWindow p 1

set_option maxRecDepth 16000 in
theorem Scheduled.to_sail {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (path : Scheduled base env tick s events out)
    (placement : PositivePlacement base scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailPath env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | done tag start => exact ⟨m, .done tag m start, view, fun _ _ => rfl⟩
  | wrapper front _ ih =>
    obtain ⟨middle, native, midView, midSys⟩ := front.to_sail board view
    obtain ⟨last, remain, outView, outSys⟩ := ih (fun e h => rights e (List.mem_append_right _ h))
      (board.of_system midSys) midView
    exact ⟨last, .wrapper native remain, outView, midSys.trans outSys⟩
  | @product tick s mid out head tail code place front _ ih =>
    have sameExec (tag : Nat) (cpu : CPU)
        (allowed : cpu.mem.canExec (calleeBase base) (byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) = true) :
        (env.advance tag cpu).canExec (calleeBase base) (byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) = true :=
      (canExec_cells_eq _ _ _ _ (fun i h => env.preserves tag cpu _ (placement.held.product i h))).symm.trans allowed
    have ram (e : List Access) (hit : e ∈ head) (a : Access) (belongs : a ∈ e) (data : a.isData = true) :
        RAMWindow a.span.1 a.span.2 :=
      data_window_of_scope (rights e (List.mem_append_left _ hit) a belongs) placement.ram data
    have prepared := front.placement code place
      (fun i h => placement.held.product i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) sameExec ram
    obtain ⟨middle, native, midView, midSys⟩ := front.to_sail prepared Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms
      (fun machine j profile inBounds => Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate machine j profile inBounds)
      board view
    obtain ⟨last, remain, outView, outSys⟩ := ih (fun e h => rights e (List.mem_append_right _ h))
      (board.of_system midSys) midView
    exact ⟨last, .product native remain, outView, midSys.trans outSys⟩

end Crypto.BlsFpPow.RISCV64.Standard
