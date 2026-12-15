import Proofs.Secp256k1PointAdd.RISCVAbi

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (DataGrants dataEvents dataEvents_append data_grants_of_events
  execute scalar Op callerEnter callerLeave caller_enter_data savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

theorem copy_data (shape : CopyLayout) (n : Nat) (s : CPU) :
    dataEvents (copies shape n) s = (List.range n).flatMap (fun i =>
      [Access.read ((source shape s).base + BitVec.ofNat 64 (8 * i)) .double,
        Access.write ((destination shape s).base + BitVec.ofNat 64 (8 * i)) .double]) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have split : copies shape (n + 1) = copies shape n ++
        copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * n) (shape.fromOffset + 8 * n)
          shape.loadWidth shape.storeWidth := by
      rw [copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    have preserve (k : Nat) (r : Reg) (other : r ≠ 5#5) : (execute (copies shape k) s).reg r = s.reg r := by
      induction k with
      | zero => rfl
      | succ k ihK =>
        have layout : copies shape (k + 1) = copies shape k ++
            copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * k) (shape.fromOffset + 8 * k)
              shape.loadWidth shape.storeWidth := by
          rw [copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rfl
        rw [layout, execute_append]
        let t := execute (copies shape k) s
        change (execute _ t).reg r = _
        have zero (q : CPU) (r : Reg) : (if r = 0#5 then 0#64 else q.reg r) = q.reg r := by
          by_cases h : r = 0#5
          · subst r
            exact (if_pos rfl).trans (Crypto.RISCV64.reg_zero _).symm
          · exact if_neg h
        have same : (execute (copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * k)
            (shape.fromOffset + 8 * k) shape.loadWidth shape.storeWidth) t).reg r = t.reg r := by
          simp [copyWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, other, zero]
        exact same.trans ihK
    have afterFrom : source shape (execute (copies shape n) s) = source shape s := by
      unfold source
      rw [preserve _ _ shape.notSource]
    have afterTo : destination shape (execute (copies shape n) s) = destination shape s := by
      unfold destination
      rw [preserve _ _ shape.notTarget]
    have one (state : CPU) :
        dataEvents (copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * n)
          (shape.fromOffset + 8 * n) shape.loadWidth shape.storeWidth) state =
          [Access.read ((source shape state).base + BitVec.ofNat 64 (8 * n)) .double,
            Access.write ((destination shape state).base + BitVec.ofNat 64 (8 * n)) .double] := by
      have zero : (if shape.toReg = 0#5 then 0#64 else state.reg shape.toReg) = state.reg shape.toReg := by
        by_cases h : shape.toReg = 0#5
        · rw [h, if_pos rfl]
          exact (Crypto.RISCV64.reg_zero _).symm
        · exact if_neg h
      simp [copyWord, dataEvents, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        shape.notTarget, source, destination, BitVec.ofNat_add, BitVec.add_assoc, zero]
    rw [split, dataEvents_append, ih, one, afterFrom, afterTo, List.range_succ, List.flatMap_append]
    rfl

theorem copy_grants (shape : CopyLayout) (s : CPU)
    (read : ∀ i < 12, (Access.read ((source shape s).base + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (write : ∀ i < 12, (Access.write ((destination shape s).base + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants (copies shape 12) s := by
  apply data_grants_of_events
  rw [copy_data]
  intro access present
  obtain ⟨i, bounded, present⟩ := List.mem_flatMap.mp present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact read i (List.mem_range.mp bounded)
  · exact write i (List.mem_range.mp bounded)

end Crypto.Secp256k1.PointAdd.RISCV64
