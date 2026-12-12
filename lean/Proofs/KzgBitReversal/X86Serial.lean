import Proofs.KzgBitReversal.X86Scan
import Proofs.KzgBitReversal.X86Stack

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_stack entered_frame_register entered_frame_live
  entered_frame_pc)

def invocationCode (bits stride : Nat) : List Instr :=
  entry ++ (if stride = 0 then [] else setup ++ scanCode bits stride (2 ^ bits) 0) ++ exit

theorem entry_partition : entry = saveAndAllocate ++ entryGuard := rfl

structure EntryResult (s out : Cpu) : Prop where
  pc : out.rip = s.rip + if s.regs.get .rdx = 0#64 then 129#64 else 19#64
  live : out.ms = none
  stack : out.regs.get .rsp = (stackRegion s).base
  memory : out.mem = (enteredFrame .key s).mem
  regs : ∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r

theorem entry_effect {base : Val} (s : Cpu) (site : s.rip = base + 6#64) (live : s.ms = none) (legal : CodeCanonical base) :
    EntryResult s (execute entry s) := by
  let entered := enteredFrame .key s
  have target : canonical (entered.rip + 115#64) = true := by
    rw [entered_frame_pc, site, BitVec.add_assoc, BitVec.add_assoc]
    exact legal 135 (by decide)
  obtain ⟨regs, memory, active, pc⟩ := entry_guard_effect entered ((entered_frame_live .key s).trans live) target
  rw [entry_partition, execute_append, save_outcome s live]
  refine ⟨?_, active, ?_, memory, ?_⟩
  · rw [pc, entered_frame_pc, entered_frame_register .key s .rdx (by decide)]
    by_cases empty : s.regs.get .rdx = 0#64 <;> simp [empty, BitVec.add_assoc] <;> rfl
  · rw [regs, entered_frame_stack]
    change s.regs.get .rsp - 48#64 - 8#64 = s.regs.get .rsp - 56#64
    rw [BitVec.sub_sub]
    rfl
  · intro r other
    rw [regs, entered_frame_register _ _ _ other]

structure SerialResult (bits stride : Nat) (s out : Cpu) : Prop where
  values : entries (bits := bits) (stride := stride) (s.regs.get .rdi) out.mem.read =
    reference (entries (s.regs.get .rdi) s.mem.read)
  abi : Restored s out
  frame : ∀ p, ¬(arena (s.regs.get .rdi) bits stride).Contains p →
    ¬(stackRegion s).Contains p → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem serial_call {base : Val} (bits stride : Nat) (s : Cpu) (site : s.rip = base + 6#64) (live : s.ms = none)
    (legal : CodeCanonical base) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (length : s.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)) (size : s.regs.get .rdx = BitVec.ofNat 64 stride)
    (valid : (arena (s.regs.get .rdi) bits stride).Valid) (stackValid : (stackRegion s).Valid)
    (separate : (arena (s.regs.get .rdi) bits stride).Disjoint (stackRegion s)) :
    SerialResult bits stride s (execute (invocationCode bits stride) s) := by
  have extent : 2 ^ bits * stride ≤ 2 ^ 64 := by
    change (s.regs.get .rdi).toNat + 2 ^ bits * stride ≤ 2 ^ 64 at valid
    omega
  let entered := execute entry s
  have init := entry_effect s site live legal
  by_cases empty : stride = 0
  · subst stride
    obtain ⟨result, noChange⟩ := restored_stack s entered init.live stackValid init.stack
      (fun p _ => congrArg (·.read p) init.memory) target
    rw [invocationCode, if_pos rfl, List.append_nil, execute_append]
    exact ⟨by funext row byte; exact Fin.elim0 byte, result, fun p _ outside =>
      (congrArg (·.read p) noChange).trans ((congrArg (·.read p) init.memory).trans (prologue_outside s stackValid p outside))⟩
  · let ready := execute setup entered
    let body := execute (scanCode bits stride (2 ^ bits) 0) ready
    have nonzero : s.regs.get .rdx ≠ 0#64 := by
      rw [size]
      intro h
      have zero := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideFit, BitVec.toNat_zero] at zero
      exact empty zero
    have setupPC : entered.rip = base + 25#64 := by rw [init.pc, if_neg nonzero, site, BitVec.add_assoc]; rfl
    obtain ⟨regs, pc, memory, active⟩ := setup_effect entered bits bitsFit init.live
      ((init.regs .rsi (by decide)).trans length)
    have start : ready.rip = base + 41#64 := by rw [pc, setupPC, BitVec.add_assoc]; rfl
    have pointer : ready.regs.get .rbx = s.regs.get .rdi := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using init.regs .rdi (by decide)
    have stack : ready.regs.get .rsp = (stackRegion s).base := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using init.stack
    have boot : ScanReady bits stride 0 ready := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [regs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
      · exact (init.regs .rdx (by decide)).trans size
      · exact (init.regs .rsi (by decide)).trans length
    let source := entries (bits := bits) (stride := stride) (s.regs.get .rdi) s.mem.read
    have initial : entries (bits := bits) (stride := stride) (ready.regs.get .rbx) ready.mem.read = source := by
      rw [pointer, memory, init.memory]
      funext i j
      let p := address (s.regs.get .rdi) i j
      exact prologue_outside s stackValid p (fun inside => separate p ⟨address_in_arena valid i j, inside⟩)
    have correct : PrefixCorrect source (entries (ready.regs.get .rbx) ready.mem.read) 0 := by
      rw [initial]
      exact prefix_empty source
    have bodyReady : (arena (ready.regs.get .rbx) bits stride).Valid := by rwa [pointer]
    have scan := scan_effect (2 ^ bits) 0 ready start legal active bitsFit strideFit (Nat.pos_of_ne_zero empty)
      multiple extent bodyReady (Nat.zero_add _) boot source correct
    have held : ∀ p, (stackRegion s).Contains p → body.mem.read p = (enteredFrame .key s).mem.read p := by
      intro p inside
      rw [scan.outside p (by rw [pointer]; exact fun overlap => separate p ⟨overlap, inside⟩), memory, init.memory]
    obtain ⟨abi, finalMem⟩ := restored_stack s body scan.live stackValid (scan.stack.trans stack) held target
    rw [invocationCode, if_neg empty, execute_append, execute_append, execute_append]
    refine ⟨?_, abi, ?_⟩
    · rw [finalMem]
      funext i
      have inside : first bits i < 0 + 2 ^ bits := by
        rw [Nat.zero_add]
        exact lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
      have values := scan.result i
      rw [pointer, if_pos inside] at values
      exact values
    · intro p outsideArray outsideStack
      rw [finalMem, scan.outside p (by rwa [pointer]), memory, init.memory]
      exact prologue_outside s stackValid p outsideStack

end Crypto.KzgBitReversal.X86_64
