import Proofs.BlsFpSqrt.RISCVStandardSail

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (canExec_cells_eq)
open Crypto.Keccak256 (byteLength)

abbrev BlockSail {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step
    Crypto.Poly1305.RISCV64.Op.accesses env

abbrev SailPath {P : Addr → Prop} (env : MemorySchedule P) := Crypto.BlsFpPow.RISCV64.Standard.SailPath env

private theorem append_sail {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m middle final : Machine} {s t out : CPU} {front back : List (List Access)}
    (first : SailPath env tick m s front middle t)
    (second : SailPath env (tick + front.length) middle t back final out) :
    SailPath env tick m s (front ++ back) final out := by
  induction first with
  | done => exact second
  | wrapper segment rest ih =>
    rw [List.append_assoc]
    apply Crypto.BlsFpPow.RISCV64.Standard.SailPath.wrapper segment
    apply ih
    simpa only [List.length_append, Nat.add_assoc] using second
  | product segment rest ih =>
    rw [List.append_assoc]
    apply Crypto.BlsFpPow.RISCV64.Standard.SailPath.product segment
    apply ih
    simpa only [List.length_append, Nat.add_assoc] using second

private theorem Image.valid (i : Image) :
    (i.bytes.all fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).any validPoly) = true := by
  cases i
  · exact operand_forms
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms

private theorem Image.sail_certificate (i : Image) (m : RegisterMachine) (idx : Nat)
    (profile : DecodeProfile m) (bound : idx < i.bytes.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk i.bytes m idx := by
  cases i
  · exact Crypto.BlsFpSqrt.RISCV64.Standard.sail_certificate m idx profile bound
  · exact Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate m idx profile bound

set_option maxRecDepth 16000 in
theorem Scheduled.to_sail {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)} (path : Scheduled base env tick s events out)
    (placement : Placement base scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailPath env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | done tag start => exact ⟨m, .done tag m start, view, fun _ _ => rfl⟩
  | @block tick s mid out front back ops i code place execute tail ih =>
    have sameExec (tag : Nat) (cpu : CPU)
        (allowed : cpu.mem.canExec (i.address base) (byteLength i.bytes + 2) = true) :
        (env.advance tag cpu).canExec (i.address base) (byteLength i.bytes + 2) = true :=
      (canExec_cells_eq _ _ _ _
        (fun j h => env.preserves tag cpu _ (placement.image i j h))).symm.trans allowed
    have ram (e : List Access) (hit : e ∈ front) (a : Access) (belongs : a ∈ e) (data : a.isData = true) :
        RAMWindow a.span.1 a.span.2 :=
      data_window_of_scope (rights e (List.mem_append_left _ hit) a belongs) placement.ram data
    have prepared := execute.placement code place
      (fun j h => placement.image i j (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) sameExec ram
    obtain ⟨middle, native, midView, midSys⟩ := execute.to_sail prepared i.valid
      (fun machine j profile inBounds => i.sail_certificate machine j profile inBounds) board view
    obtain ⟨last, rest, outView, outSys⟩ :=
      ih (fun e h => rights e (List.mem_append_right _ h)) (board.of_system midSys) midView
    exact ⟨last, .product native rest, outView, midSys.trans outSys⟩
  | @power tick s mid out front back execute tail ih =>
    have child : Crypto.BlsFpPow.RISCV64.Standard.PositivePlacement (calleeBase base 0) scope :=
      ⟨placement.power, placement.ram⟩
    obtain ⟨middle, native, midView, midSys⟩ :=
      execute.to_sail child (fun e h => rights e (List.mem_append_left _ h)) board view
    obtain ⟨last, rest, outView, outSys⟩ :=
      ih (fun e h => rights e (List.mem_append_right _ h)) (board.of_system midSys) midView
    exact ⟨last, append_sail native rest, outView, midSys.trans outSys⟩

end Crypto.BlsFpSqrt.RISCV64.Standard
