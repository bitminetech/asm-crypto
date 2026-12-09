import Proofs.P256PublicKey.X86Entry
import Proofs.P256PointMul.X86Restore

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointMul.X86_64 (restoreCode)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256.X86_64 (savedOffset restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

def tested (s : Cpu) := execute gate (entered s)
def rejected (s : Cpu) := execute restoreCode (tested s)

theorem closing_bytes : span 107 8 = restoreCode := by decide +kernel

private theorem framed_cells {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (p : Val) (apart : ¬(frame s).Contains p) :
    (byteView (framed s).mem).cells p = (byteView s.mem).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, framed_outside c p apart]

theorem native_gate {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s) :
    Tested (entered s) (tested s) := by
  have start := enter_native c
  have table : (entered s).rip + 0x268e#64 = (constants base).base + 104#64 := by
    rw [start.pc]
    simp only [constants, BitVec.add_assoc]
    rfl
  have held p (inside : (constants base).Contains p) :
      (byteView (framed s).mem).cells p = (byteView s.mem).cells p :=
    framed_cells c p (fun near => c.frameTable p ⟨near, inside⟩)
  have onTable := read_limbs_on c.tableRead.valid held 104 (by change 136 ≤ 336; decide)
  have words : orderAt (entered s) = orderWords := by
    unfold orderAt
    rw [table, start.memory]
    simp only [byteView_read64]
    exact onTable.trans c.orderLiteral
  have jump : canonical ((entered s).rip + 404#64) = true := by
    rw [start.pc, BitVec.add_assoc]
    exact c.rejectTarget
  exact test_scalar (entered s) start.live words jump

structure Rejected (s t : Cpu) : Prop where
  status : t.regs.get .rax = 4#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  outside : ∀ q, ¬(frame s).Contains q → t.mem.read q = s.mem.read q
  live : t.ms = none

theorem rejected_returns {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (bad : valid (inputValue s) = false) : (tested s).rip = base + 454#64 ∧ Rejected s (rejected s) := by
  have start := enter_native c
  have gate := native_gate c
  have stack : (tested s).regs.get .rsp = s.regs.get .rsp - 344#64 := gate.stack.trans start.stack
  have mem : (tested s).mem = (framed s).mem := gate.memory.trans start.memory
  have returnedAt : (tested s).regs.get .rsp + 296#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have frameAt : (tested s).regs.get .rsp + 296#64 = (spills s).base := by
    rw [stack, spills_base]
    bv_omega
  have held q (inside : (returnSlot s).Contains q) :
      (byteView (framed s).mem).cells q = (byteView s.mem).cells q :=
    framed_cells c q (fun near => c.frameReturn q ⟨near, inside⟩)
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView (framed s).mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have destination : canonical ((tested s).mem.readSize .q ((tested s).regs.get .rsp + 296#64 + 48#64)) = true := by
    rw [returnedAt, mem, link]
    exact c.returnCanonical
  have effect : rejected s = restoredState (tested s) 296#64 7 :=
    caller_leave_execution (tested s) 296#64 7 gate.live destination
  obtain ⟨sp, pc, restoredMem⟩ := restored_stack_and_link (tested s) 296#64 7
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [gate.pc, start.key, bad, start.pc, BitVec.add_assoc]
    rfl
  · rw [effect, restored_status]
    exact gate.status
  · rw [effect, pc, returnedAt, mem, link]
  · rw [effect, sp, stack]
    bv_omega
  · intro i
    rw [effect, restored_register, frameAt]
    rw [mem, (framed_effect s c.live).memory, ← frame_saved_memory .entry s, spills_base]
    exact frame_saved_word .entry s i
  · intro q away
    rw [effect, restoredMem, mem]
    exact framed_outside c q away
  · rw [effect, restored_live]
    exact gate.live

end Crypto.P256.PublicKey.X86_64
