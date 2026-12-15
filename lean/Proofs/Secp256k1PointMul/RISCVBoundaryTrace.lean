import Proofs.Secp256k1PointMul.RISCVNative

namespace Crypto.Secp256k1.PointMul.RISCV64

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

theorem fragment_public {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment (imagesAt 0) .main off ops = true) (pc : s.pc = t.pc)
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

theorem save_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations saveCode s = observations saveCode t := by
  apply fragment_public (boundary_checked 0).1 pc
  unfold saveCode
  rw [lift_data, lift_data, caller_enter_data, caller_enter_data]
  simp only [Crypto.Poly1305.RISCV64.reservedStack, stack]

theorem copy_public {s t : CPU} (shape : CopyLayout) (n offset : Nat)
    (checked : checkFragment (imagesAt 0) .main offset (liftPoly (copies shape n)) = true)
    (pc : s.pc = t.pc) (src : source shape s = source shape t) (dst : destination shape s = destination shape t) :
    observations (liftPoly (copies shape n)) s = observations (liftPoly (copies shape n)) t := by
  apply fragment_public checked pc
  rw [lift_data, lift_data, PointAdd.RISCV64.copy_data, PointAdd.RISCV64.copy_data, src, dst]

theorem pointer_public {s t : CPU} (pc : s.pc = t.pc) :
    observations enterPointers s = observations enterPointers t :=
  fragment_public (boundary_checked 0).2.1 pc rfl

theorem seed_public {s t : CPU} (pc : s.pc = t.pc) :
    observations seedIndex s = observations seedIndex t :=
  fragment_public (boundary_checked 0).2.2.2.2.2.2.1 pc rfl

theorem zero_public {s t : CPU} (off offset : Nat)
    (checked : checkFragment (imagesAt 0) .main offset (zeroCoordinate off) = true)
    (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations (zeroCoordinate off) s = observations (zeroCoordinate off) t := by
  apply fragment_public checked pc
  have access (off : Nat) (indices : List Nat) (s : CPU) :
      dataEvents (indices.map (fun i => Crypto.X25519.Invert.RISCV64.scalar
        (.store .double 0 2 (BitVec.ofNat 64 (off + 8 * i))) 2)) s =
      indices.map (fun i => Access.write (s.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) .double) := by
    induction indices generalizing s with
    | nil => rfl
    | cons i rest ih =>
      change Access.write (s.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) .double ::
        dataEvents _ ((s.advance 2).write _) = _
      rw [ih]
      rfl
  unfold zeroCoordinate
  rw [access, access, stack]

private theorem restore_data (slots : List FrameSlot) (valid : ∀ slot ∈ slots, slot.register ≠ 2#5) (s : CPU) :
    Crypto.Poly1305.RISCV64.dataEvents
      ((slots.map fun slot => Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset 288 slot)) 2) ++
        [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 400#64) 2,
         Crypto.Poly1305.RISCV64.scalar .ret 2]) s =
      slots.map (fun slot => Access.read (frameSlotAddress 288 s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let next := (s.advance 2).put slot.register (s.mem.read64 (frameSlotAddress 288 s slot))
    have restValid (other : FrameSlot) (hit : other ∈ rest) : other.register ≠ 2#5 :=
      valid other (List.mem_cons_of_mem _ hit)
    change Access.read (frameSlotAddress 288 s slot) .double ::
      Crypto.Poly1305.RISCV64.dataEvents
        ((rest.map fun other => Crypto.Poly1305.RISCV64.scalar
          (.load .double other.register 2#5 (savedOffset 288 other)) 2) ++
          [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 400#64) 2,
           Crypto.Poly1305.RISCV64.scalar .ret 2]) next =
      Access.read (frameSlotAddress 288 s slot) .double ::
        rest.map (fun other => Access.read (frameSlotAddress 288 s other) .double)
    rw [ih restValid next]
    have stack : next.reg 2#5 = s.reg 2#5 := by
      unfold next
      simp [Crypto.RISCV64.reg_put, Ne.symm (valid slot List.mem_cons_self)]
    simp only [frameSlotAddress, stack]

theorem restore_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations restoreCode s = observations restoreCode t := by
  apply fragment_public (boundary_checked 0).2.2.2.2.2.2.2.2 pc
  unfold restoreCode
  rw [lift_data, lift_data]
  have valid (slot : FrameSlot) (h : slot ∈ frameSlots) := (frame_slot_registers slot h).2
  change _ = _
  unfold callerLeave
  rw [restore_data _ valid, restore_data _ valid]
  simp only [frameSlotAddress, stack]

end Crypto.Secp256k1.PointMul.RISCV64
