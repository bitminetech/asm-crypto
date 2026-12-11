import Proofs.Ed25519PointMul.RISCV64OutputReplay

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode forwardEven)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.SHA512Block.RISCV64 (run_linear_pc)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def returnCode := callerLeave 384
def returned (s : CPU) := execute returnCode s

private theorem loadSlots (slots : List FrameSlot) (s : CPU) (locals : Nat)
    (supported : slots.all (fun slot => decide (slot.register ≠ 2#5)) = true) :
    dataEvents (slots.map (fun slot => Crypto.Poly1305.RISCV64.scalar
      (.load .double slot.register 2#5 (savedOffset locals slot)) 2)) s =
      slots.map (fun slot => Access.read (frameSlotAddress locals s slot) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at supported
    let instruction := Crypto.Poly1305.RISCV64.scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2
    change Access.read (frameSlotAddress locals s slot) .double :: dataEvents _ (instruction.step s) = _
    have stack : (instruction.step s).reg 2#5 = s.reg 2#5 := by
      apply instruction.keeps_register
      change some slot.register ≠ some (2#5 : Crypto.RISCV64.Reg)
      exact fun eq => supported.1 (Option.some.inj eq)
    rw [ih _ supported.2]
    simp only [List.map_cons, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro slot _
    rw [frameSlotAddress, stack]
    rfl

private theorem callerLeaveData (n : Nat) (s : CPU) :
    dataEvents (callerLeave n) s = frameSlots.map (fun slot =>
      Access.read (s.reg 2#5 + savedOffset n slot) .double) := by
  unfold callerLeave
  rw [dataEvents_append]
  have noData (u : CPU) : dataEvents
      [Crypto.Poly1305.RISCV64.scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (n + 112))) 2,
        Crypto.Poly1305.RISCV64.scalar .ret 2] u = [] := rfl
  rw [noData, List.append_nil, loadSlots _ _ _ (by decide +kernel)]
  rfl


theorem returnReplay {base : Addr} (c : Call base) {s : CPU} {prior : List (List Access)}
    (path : Trace base c.cpu c.start prior s) (ready : LoopBoundary c s 0) :
    Trace base c.cpu (copied s) (observePolyCode returnCode (copied s)) (returned (copied s)) := by
  have copy := copyReplay c path ready
  have full := path.append copy
  have pc : (copied s).pc = base + 352#64 := by
    have adv := run_linear_pc outputCode s (by decide +kernel)
    rw [show s.pc = base + 254#64 from ready.pc, BitVec.add_assoc] at adv
    exact adv
  have sp : (copied s).reg 2#5 = (frameRegion c.cpu).base :=
    (execute_keeps_register outputCode s 2#5 (by decide +kernel)).trans ready.stack
  have grant (a : Access) (found : a ∈ dataEvents returnCode (copied s)) :
      a.permitted (copied s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change a ∈ dataEvents (callerLeave 384) (copied s) at found
    rw [callerLeaveData] at found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp found
    have index := of_decide_eq_true (List.all_eq_true.mp
      (show frameSlots.all (fun r => decide (r.index < 13)) = true by decide +kernel) slot here)
    let window := (c.currentStack full).slice 752 496 (by decide) (by decide) (by decide)
    let word := window.slice (384 + 8 * slot.index) 8 (by omega) (by omega) (by decide)
    simp only [sp]
    refine ⟨?_, word.ram⟩
    change ((((frameRegion c.cpu).base + savedOffset 384 slot).toNat % 8 == 0) &&
      (copied s).mem.canRead ((frameRegion c.cpu).base + savedOffset 384 slot) 8) = true
    rw [show ((frameRegion c.cpu).base + savedOffset 384 slot).toNat % 8 = 0 from word.aligned,
      show (copied s).mem.canRead ((frameRegion c.cpu).base + savedOffset 384 slot) 8 = true from word.readable]
    rfl
  exact segment (start := 128) (count := 15) returnCode (c.wrapper.native full)
    pc (pc.symm ▸ forwardEven base 352 (by have := c.aligned; omega) (by decide))
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (c.permissions.preserved full.permissions) grant

structure ReturnEffect (initial input out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  stack : out.reg 2#5 = initial.reg 2#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = input.reg r
  memory : out.mem = input.mem

theorem returnEffect {base : Addr} (c : Call base) {s : CPU} (cursor : LoopBoundary c s 0)
    (saved : ∀ i : Fin 13, (copied s).mem.read64 (savedBase c.start + BitVec.ofNat 64 (8 * i.val)) =
       c.cpu.reg (frameSlot i.val).register) :
    ReturnEffect c.cpu (copied s) (returned (copied s)) := by
  let t := copied s
  have sp : t.reg 2#5 = c.cpu.reg 2#5 - 496#64 := by
    rw [show t.reg 2#5 = _ from (execute_keeps_register outputCode s 2#5 (by decide +kernel)).trans cursor.stack,
      frameBase c, reservedStack, c.startReg]
  have slots : t.reg 2#5 + 384#64 = savedBase c.start := by
    rw [sp, savedBase, c.startReg]
    bv_omega
  have link : t.mem.read64 (savedBase c.start) = c.cpu.reg 1#5 := by simpa using saved ⟨0, by decide⟩
  have resetStatus (u : CPU) : (execute [scalar (.addi 10 0 0) 2] u).reg 10#5 = 0#64 := by
    simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]
  have status : t.reg 10#5 = 0#64 := by
    unfold t copied
    rw [outputShape, execute_append]
    exact resetStatus _
  refine ⟨?_, ?_, ?_, ?_, ?_, caller_return_memory 384 t⟩
  · change (execute (callerLeave 384) t).pc = _
    rw [caller_return_pc, slots, link]
    exact align_link _ c.returnEven
  · change (execute (callerLeave 384) t).reg 2#5 = _
    rw [caller_return_stack, sp, BitVec.sub_add_cancel]
  · exact (execute_keeps_register returnCode t 10#5 (by decide +kernel)).trans status
  · intro i
    have list : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [list]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    change (execute (callerLeave 384) t).reg (frameSlot i.val).register = _
    rw [caller_return_slot 384 t _ present, frameSlotAddress, savedOffset, frameSlot_index i,
      BitVec.ofNat_add, ← BitVec.add_assoc, slots]
    exact saved i
  · intro r h
    rcases h with rfl | rfl
    · exact execute_keeps_register returnCode t 3#5 (by decide +kernel)
    · exact execute_keeps_register returnCode t 4#5 (by decide +kernel)

end Crypto.Ed25519.PointMul.RISCV64
