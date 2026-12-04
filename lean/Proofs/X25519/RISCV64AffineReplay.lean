import Proofs.X25519.RISCV64RoundReplay
import Proofs.X25519.RISCV64FinalLoad

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op CodeRights LinkedCodeLoaded TableLoaded boundary boundaryEvents)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (FieldElement)
open EthLib.Base.ByteOrder (ofLE)

private def inverseImage : Crypto.X25519.Invert.RISCV64.Routine → Image
  | .invert => .leaf .invert
  | .multiply => .leaf .mul

private theorem inverse_base (routine : Crypto.X25519.Invert.RISCV64.Routine) (base : Addr) :
    routine.address (inverseBase base) = (inverseImage routine).address base := by
  cases routine
  · change base + BitVec.ofNat 64 (routineOffset .invert) + 0#64 = _
    rw [BitVec.add_zero]
    rfl
  · change (base + BitVec.ofNat 64 (routineOffset .invert)) +
      BitVec.ofNat 64 Crypto.X25519.Invert.RISCV64.multiplyOffset = _
    rw [BitVec.add_assoc]
    rfl

private theorem inverse_bytes (routine : Crypto.X25519.Invert.RISCV64.Routine) :
    routine.bytes = (inverseImage routine).bytes := by cases routine <;> rfl

theorem NativeImages.linked_inverse {base : Addr} {s : CPU} (images : NativeImages base s) :
    LinkedCodeLoaded (inverseBase base) s.mem := by
  refine ⟨?_, ?_⟩
  · intro routine
    rw [inverse_base, inverse_bytes]
    exact images.bytes (inverseImage routine)
  · intro routine i hi
    rw [inverse_bytes] at hi
    rw [inverse_base]
    exact images.readOnly _ _ hi

theorem NativeImages.inverse_grants {base : Addr} {s : CPU} (images : NativeImages base s)
    (even : base.toNat % 2 = 0) : CodeRights (inverseBase base) s := by
  refine ⟨fun routine => ?_⟩
  rw [inverse_base, inverse_bytes]
  exact images.grants _ ((inverseImage routine).aligned even)

private theorem NativePath.keeps_cell {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (p : Addr) (readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s out events image off op site pc even grants tail ih =>
    exact (ih (by simpa only [op.permissions] using readOnly)).trans (op.protected_cell s p grants readOnly)

theorem table_after {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (table : TableLoaded (inverseBase base) s.mem) :
    TableLoaded (inverseBase base) out.mem := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [read8_of_cell _ (path.keeps_cell _ (table.readOnly j hj))]
    exact table.bytes j hj
  · intro j hj
    exact path.readable _ 1 (table.grant j hj)
  · intro j hj
    simpa only [path.permissions] using table.readOnly j hj

theorem final_swaps_replayed {base : Addr} {s out : CPU} {last : Bool}
    (pair : SwapPair base 20 21 last (finalMask.step s) out) (pc : s.pc = base + 404#64)
    (bit : s.reg 20 = BitVec.ofNat 64 last.toNat) (even : base.toNat % 2 = 0)
    (images : NativeImages base s) (area : InverseArea s) :
    ∃ events, NativePath base s events out := by
  have mark := top_fragment (ops := [finalMask]) (by decide +kernel) pc (images.grants .top even)
    (by exact ⟨rfl, trivial⟩)
  have start : (finalMask.step s).pc = base + BitVec.ofNat 64 (prepareOffset 20) := by
    rw [final_mask s last bit]
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have stack : (finalMask.step s).reg 2 = s.reg 2 := by
    rw [final_mask s last bit]
    simp (config := {decide := true}) [reg_put, reg_advance]
  obtain ⟨_, swaps⟩ := pair.replayed start even (mark.images images) (area.keep mark stack) rfl rfl rfl
  exact ⟨_, mark.append swaps⟩

theorem inverse_replayed {base : Addr} {s out : CPU}
    (call : InverseCall base s out) (pc : s.pc = base + 428#64)
    (even : base.toNat % 2 = 0) (images : NativeImages base s) :
    NativePath base s (callEvents inverseSite s ++ boundaryEvents (called inverseSite s)) out := by
  have effect := call_effect base inverseSite s pc
  have loaded := images.linked_inverse
  rw [← effect.memory] at loaded
  have entry := top_native_call inverseSite pc (images.grants .top even)
  exact entry.append (NativePath.of_inverse call.path loaded)

theorem final_inverse_replayed {base : Addr} {s : CPU}
    (pc : s.pc = base + 428#64)
    (align : base.toNat % 8 = 0) (images : NativeImages base s) (area : InverseArea s)
    (table : TableLoaded (inverseBase base) s.mem) :
    ∃ out events, InverseCall base s out ∧ NativePath base s events out := by
  have even : base.toNat % 2 = 0 := by omega
  have initial := images.inverse_grants even
  have effect := call_effect base inverseSite s pc
  have calledRights : CodeRights (inverseBase base) (called inverseSite s) := by
    refine ⟨fun r => ⟨(initial.permits r).align, ?_⟩⟩
    rw [effect.memory]
    exact (initial.permits r).executable
  have call := inverse_call pc align area images.linked_inverse calledRights table
  have replay := inverse_replayed call pc even images
  exact ⟨_, _, call, replay⟩

end Crypto.X25519.Ladder.RISCV64
