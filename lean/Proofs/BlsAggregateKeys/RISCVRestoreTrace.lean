import Proofs.BlsAggregateKeys.RISCVRestore
import Proofs.BlsAggregateKeys.RISCVIteration
namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (checkFragment fetch_head)
open Crypto.X25519.Invert.RISCV64 (Op observations execute)
open Crypto.Secp256k1.PointAdd.RISCV64 (CopyLayout copies source destination)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_data savedOffset frameSlotAddress frame_slot_registers)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

def dataEvents : List Op → CPU → List Access
  | [], _ => []
  | head :: tail, s => (head.accesses s).drop 1 ++ dataEvents tail (head.step s)

private theorem fixed_arity (op : Op) (s t : CPU) :
    ((op.accesses s).drop 1).length = ((op.accesses t).drop 1).length := by
  cases op with
  | shiftRight => rfl
  | core op =>
    cases op with
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    | core op =>
      cases op with
      | mul | sltu => rfl
      | core op =>
        cases op with
        | addImmediateWord => rfl
        | core instr =>
          cases instr with
          | sub | lui | jal => rfl
          | scalar i => rcases i with ⟨i, _⟩; cases i <;> rfl

theorem fragment_public {entry : CPU} {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment (imagesAt entry) .main off ops = true) (pc : s.pc = t.pc)
    (data : dataEvents ops s = dataEvents ops t) : observations ops s = observations ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    have flat : (i.accesses s).drop 1 ++ dataEvents tail (i.step s) =
        (i.accesses t).drop 1 ++ dataEvents tail (i.step t) := data
    obtain ⟨same, after⟩ := List.append_inj flat (fixed_arity i s t)
    have head : i.accesses s = i.accesses t := by
      calc
        _ = .fetch s.pc i.width :: (i.accesses s).drop 1 := fetch_head i s
        _ = .fetch t.pc i.width :: (i.accesses t).drop 1 := by rw [pc, same]
        _ = _ := (fetch_head i t).symm
    cases tail with
    | nil => exact congrArg (· :: []) head
    | cons j rest =>
      have straight : i.linear = true := by simpa using checked.1.2
      have next : (i.step s).pc = (i.step t).pc := by rw [i.linear_pc straight s, i.linear_pc straight t, pc]
      exact congrArg₂ List.cons head (ih checked.2 next after)

private theorem lift_data (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    dataEvents (liftPoly ops) s = Crypto.Poly1305.RISCV64.dataEvents ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    change (op.accesses s).drop 1 ++ dataEvents (liftPoly ops) (op.step s) =
      (op.accesses s).drop 1 ++ Crypto.Poly1305.RISCV64.dataEvents ops (op.step s)
    rw [ih]

private theorem restore_data (slots : List FrameSlot) (valid : ∀ slot ∈ slots, slot.register ≠ 2#5) (s : CPU) :
    Crypto.Poly1305.RISCV64.dataEvents
      ((slots.map fun slot => Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset 384 slot)) 2) ++
        [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 496#64) 2,
         Crypto.Poly1305.RISCV64.scalar .ret 2]) s =
      slots.map (fun slot => Access.read (frameSlotAddress 384 s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let next := (s.advance 2).put slot.register (s.mem.read64 (frameSlotAddress 384 s slot))
    have restValid (other : FrameSlot) (hit : other ∈ rest) : other.register ≠ 2#5 :=
      valid other (List.mem_cons_of_mem _ hit)
    change Access.read (frameSlotAddress 384 s slot) .double ::
      Crypto.Poly1305.RISCV64.dataEvents
        ((rest.map fun other => Crypto.Poly1305.RISCV64.scalar
          (.load .double other.register 2#5 (savedOffset 384 other)) 2) ++
          [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 496#64) 2,
           Crypto.Poly1305.RISCV64.scalar .ret 2]) next =
      Access.read (frameSlotAddress 384 s slot) .double ::
        rest.map (fun other => Access.read (frameSlotAddress 384 s other) .double)
    rw [ih restValid next]
    have stack : next.reg 2#5 = s.reg 2#5 := by
      unfold next
      simp [Crypto.RISCV64.reg_put, Ne.symm (valid slot List.mem_cons_self)]
    simp only [frameSlotAddress, stack]

theorem restore_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations restore s = observations restore t := by
  apply fragment_public (fragments s).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pc
  rw [restore_bytes]
  rw [lift_data, lift_data]
  have valid (slot : FrameSlot) (h : slot ∈ frameSlots) := (frame_slot_registers slot h).2
  change _ = _
  unfold callerLeave
  rw [restore_data _ valid, restore_data _ valid]
  simp only [frameSlotAddress, stack]

end Crypto.BlsAggregateKeys.RISCV64
