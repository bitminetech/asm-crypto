import Proofs.BlsFpPow.RISCVStandardWindows

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.RISCV64 (Addr CPU Access Reg reg_put)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (scalar)

theorem operands_append (base : Addr) (before after : List Op) (off : Nat) (s : CPU) :
    (operandsAllowed base before off s ∧
      operandsAllowed base after (off + (before.map Op.width).sum) (execute before s)) →
    operandsAllowed base (before ++ after) off s := by
  induction before generalizing off s with
  | nil => simpa [operandsAllowed, execute] using And.right
  | cons op tail ih =>
    intro h
    obtain ⟨⟨pc, granted, remaining⟩, later⟩ := h
    refine ⟨pc, granted, ih (off := off + op.width) (s := op.step s) ⟨remaining, ?_⟩⟩
    simpa only [execute, List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using later

private theorem spill_address (s : CPU) (index : Nat) :
    localBase s + BitVec.ofNat 64 (816 + 8 * index) =
      (fullStack s).base + BitVec.ofNat 64 (896 + 8 * index) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
  change (s.reg 2#5 - 928#64 + 816#64) + BitVec.ofNat 64 (8 * index) =
    (s.reg 2#5 - 1008#64 + 896#64) + BitVec.ofNat 64 (8 * index)
  rw [show s.reg 2#5 - 928#64 + 816#64 = s.reg 2#5 - 1008#64 + 896#64 by bv_omega]

private theorem save_pc (s : CPU) (lane : FrameSlot) : ((save lane).step s).pc = s.pc + 4#64 := rfl
private theorem save_stack (s : CPU) (lane : FrameSlot) : ((save lane).step s).reg 2#5 = s.reg 2#5 := rfl

set_option maxRecDepth 16000 in
theorem spills_permitted {base : Addr} (c : Invocation base) (lanes : List FrameSlot) (off : Nat) (s : CPU)
    (each : ∀ lane ∈ lanes, lane.index < 13)
    (length : off + 4 * lanes.length ≤ 56)
    (even : off % 2 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 off) (stack : s.reg 2#5 = localBase c.cpu)
    (perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    operandsAllowed base (lanes.map save) off s := by
  induction lanes generalizing off s with
  | nil => trivial
  | cons lane tail ih =>
    let op := save lane
    have fetch := fetch_permission place pc c.codeAligned even (size := 4)
      (by
        have fit : off + 4 ≤ 56 := by simp at length; omega
        exact fit.trans (by decide +kernel))
    have writability := Window.writable _ s.mem c.stackWindow (fun p h => by
      rw [mem_write_stable perms]
      exact c.writableStack p h)
      (896 + 8 * lane.index) (by omega) (by change 896 + 8 * lane.index + 8 ≤ 1008; have := each lane (by simp); omega)
    have data : (Access.write (s.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)) .double).permitted s.mem = true ∧
        Crypto.RISCV64.SailPort.RAMWindow (s.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)) 8 := by
      rw [stack, spill_address]
      exact writability
    have safe : Crypto.RISCV64.SailPort.OperandMemory s (op.accesses s) :=
      fetch_store fetch data.1 data.2
    refine ⟨pc, safe, ?_⟩
    have nextPC : (op.step s).pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [show (op.step s).pc = _ from save_pc s lane, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have nextStack : (op.step s).reg 2#5 = localBase c.cpu := (save_stack s lane).trans stack
    have nextPerm (p : Addr) : ((op.step s).mem.perm p) = c.cpu.mem.perm p :=
      (op.permissions s p).trans (perms p)
    have nextPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base (op.step s).mem := by
      refine ⟨place.window, ?_, place.packed⟩
      simp only [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x)]
      exact place.executable
    apply ih (off := off + 4) (s := op.step s) (fun v h => each v (List.mem_cons_of_mem _ h))
      (by simp at length; omega) (by omega) nextPC nextStack nextPerm nextPlace

def reserve : Op := .core (scalar (.addi 2 2 (-928#64)) 4)
def entryMoves : List Op := [.core (scalar (.add 9 0 12) 2), .core (scalar (.add 18 0 11) 2)]

set_option maxRecDepth 17000 in
private theorem capture_fragments :
    parse 0 = some reserve ∧
    (addresses (frameSlots.map save) 4).map parse = (frameSlots.map save).map some ∧
    (addresses entryMoves 56).map parse = entryMoves.map some := by
  decide +kernel

private theorem reserved_stack (s : CPU) : (reserve.step s).reg 2#5 = localBase s := by
  change ((s.advance 4).put 2#5 (s.reg 2#5 + (-928#64))).reg 2#5 = _
  simp [reg_put, localBase, BitVec.sub_eq_add_neg]

private theorem capture_layout : capture = ([reserve] ++ frameSlots.map save) ++ entryMoves := rfl

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

private theorem run_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem Serial.chain {base : Addr} {s : CPU} {a b : List Op}
    (before : Serial base s (observations a s) (execute a s))
    (after : Serial base (execute a s) (observations b (execute a s)) (execute b (execute a s))) :
    Serial base s (observations (a ++ b) s) (execute (a ++ b) s) := by
  rw [observations_append, run_append]
  exact before.append after

set_option maxRecDepth 16000 in
private theorem capture_alloc {base : Addr} (c : Invocation base) :
    Serial base c.cpu (observations [reserve] c.cpu) (reserve.step c.cpu) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have fetch := fetch_permission c.wrapperPlacement pc c.codeAligned (by decide) (size := 4) (by decide +kernel)
  exact Serial.single capture_fragments.1 pc c.wrapper c.wrapperPlacement (fetch_only fetch)

private def savedEntry (s : CPU) : CPU := execute (frameSlots.map save) (reserve.step s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
private theorem spill_from {base : Addr} (c : Invocation base) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 4) (stack : s.reg 2#5 = localBase c.cpu)
    (permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p) (code : Code base s)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations (frameSlots.map save) s) (execute (frameSlots.map save) s) := by
  have grants := spills_permitted c frameSlots 4 s (by decide +kernel) (by decide) (by decide)
    pc stack permissions placed
  exact checked_fragment capture_fragments.2.1 code placed grants

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private theorem capture_spilled {base : Addr} (c : Invocation base) :
    Serial base c.cpu (observations ([reserve] ++ frameSlots.map save) c.cpu) (savedEntry c.cpu) := by
  let s := c.cpu
  let afterReserve := reserve.step s
  have allocation := capture_alloc c
  have atSave : afterReserve.pc = base + BitVec.ofNat 64 4 := by
    change s.pc + 4#64 = _
    rw [c.pc]
  have placed := allocation.keeps_placement c.wrapperPlacement
  have code : Code base afterReserve := allocation.keeps_own_code c.wrapper c.wrapperPlacement
  have spill := spill_from c afterReserve atSave (reserved_stack s) (fun p => reserve.permissions s p) code placed
  have combined := @Serial.append base s afterReserve (savedEntry s) (observations [reserve] s)
    (observations (frameSlots.map save) afterReserve) allocation spill
  have observed : observations ([reserve] ++ frameSlots.map save) s =
      observations [reserve] s ++ observations (frameSlots.map save) afterReserve :=
    observations_append [reserve] (frameSlots.map save) s
  exact observed.symm ▸ combined

private theorem savedEntry_pc {base : Addr} (c : Invocation base) :
    (savedEntry c.cpu).pc = base + BitVec.ofNat 64 56 := by
  have afterReserve : (reserve.step c.cpu).pc = base + BitVec.ofNat 64 4 := by
    change c.cpu.pc + 4#64 = _
    rw [c.pc]
  unfold savedEntry
  rw [(spilled_fields _).1, afterReserve, BitVec.add_assoc]
  rfl

set_option maxRecDepth 16000 in
private theorem capture_moves {base : Addr} (s : CPU) (aligned : base.toNat % 2 = 0)
    (atMoves : s.pc = base + BitVec.ofNat 64 56) (code : Code base s)
    (place : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    Serial base s (observations entryMoves s) (execute entryMoves s) := by
  have first := fetch_only (fetch_permission place atMoves aligned (by decide) (size := 2) (by decide +kernel))
  let moved := (Op.core (scalar (.add 9 0 12) 2)).step s
  have atLast : moved.pc = base + BitVec.ofNat 64 58 := by
    change s.pc + 2#64 = _
    rw [atMoves, BitVec.add_assoc]
    rfl
  have movedPlace : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base moved.mem := place
  have second := fetch_only (fetch_permission movedPlace atLast aligned (by decide) (size := 2) (by decide +kernel))
  have moves : operandsAllowed base entryMoves 56 s := ⟨atMoves, first, atLast, second, trivial⟩
  exact checked_fragment capture_fragments.2.2 code place moves

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem capture_path {base : Addr} (c : Invocation base) :
    Serial base c.cpu (observations capture c.cpu) (execute capture c.cpu) ∧ Captured c.cpu (execute capture c.cpu) := by
  have before := capture_spilled c
  have after := capture_moves (savedEntry c.cpu) c.codeAligned (savedEntry_pc c)
    (before.keeps_own_code c.wrapper c.wrapperPlacement) (before.keeps_placement c.wrapperPlacement)
  let pre := [reserve] ++ frameSlots.map save
  have positioned : execute pre c.cpu = savedEntry c.cpu := run_append [reserve] (frameSlots.map save) c.cpu
  have pointer := (congrArg (fun ops => execute ops c.cpu) capture_layout).trans
    ((run_append pre entryMoves c.cpu).trans (congrArg (execute entryMoves) positioned))
  have seen := (congrArg (fun ops => observations ops c.cpu) capture_layout).trans
    ((observations_append pre entryMoves c.cpu).trans
      (congrArg (fun cpu => observations pre c.cpu ++ observations entryMoves cpu) positioned))
  have joined := @Serial.append base c.cpu (savedEntry c.cpu) (execute entryMoves (savedEntry c.cpu))
    (observations pre c.cpu) (observations entryMoves (savedEntry c.cpu)) before after
  have trace : Serial base c.cpu (observations capture c.cpu) (execute entryMoves (savedEntry c.cpu)) :=
    Eq.mpr (congrArg (fun events => Serial base c.cpu events (execute entryMoves (savedEntry c.cpu))) seen) joined
  exact ⟨Eq.mpr (congrArg (Serial base c.cpu (observations capture c.cpu)) pointer) trace, capture_effect c.cpu⟩

end Crypto.BlsFpPow.RISCV64.Standard
