import Proofs.P256PointAdd.X86Frame
import Proofs.P256PointLoad.WordMemory
import Proofs.X86_64.Memory64
import Proofs.HMACSHA256.X86Setup
import Proofs.ModularAdd.ARMMemory

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (q_trunc)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

structure RCX.CopyLayout where
  fromReg : GPR
  toReg : GPR
  fromOffset : Nat
  toOffset : Nat
  loadWidth : Nat → Nat
  storeWidth : Nat → Nat
  notSource : fromReg ≠ .rcx
  notTarget : toReg ≠ .rcx

def copyIn : RCX.CopyLayout :=
  ⟨.rdi, .rsp, 0, 0, (fun i => if i = 0 then 3 else 4), (fun i => if i = 0 then 4 else 5),
    by decide, by decide⟩

def copyInSecond : RCX.CopyLayout :=
  ⟨.rsi, .rsp, 0, 96, (fun i => if i = 0 then 3 else 4), (fun i => if i < 4 then 5 else 8),
    by decide, by decide⟩

def copyOut : RCX.CopyLayout :=
  ⟨.rsp, .rbx, 192, 0, (fun _ => 8), (fun i => if i = 0 then 3 else 4), by decide, by decide⟩

def RCX.source (shape : RCX.CopyLayout) (s : Cpu) : Region :=
  ⟨s.regs.get shape.fromReg + BitVec.ofNat 64 shape.fromOffset, 96⟩

def RCX.destination (shape : RCX.CopyLayout) (s : Cpu) : Region :=
  ⟨s.regs.get shape.toReg + BitVec.ofNat 64 shape.toOffset, 96⟩

def RCX.copyAt (shape : RCX.CopyLayout) (i : Nat) : List Instr :=
  RCX.copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * i) (shape.fromOffset + 8 * i)
    (shape.loadWidth i) (shape.storeWidth i)

def RCX.copies (shape : RCX.CopyLayout) (n : Nat) : List Instr := (List.range n).flatMap (RCX.copyAt shape)

theorem input_copy_shape : RCX.copies copyIn 12 = copyFirst := by decide +kernel
theorem second_copy_shape : RCX.copies copyInSecond 12 = copySecond := by decide +kernel
theorem output_copy_shape : RCX.copies copyOut 12 = copyOutput := by decide +kernel

structure RCX.Copied (shape : RCX.CopyLayout) (s t : Cpu) (n : Nat) : Prop where
  memory : byteView t.mem = writeWords (byteView s.mem) (RCX.destination shape s).base
    (fun i => (byteView s.mem).read64 ((RCX.source shape s).base + BitVec.ofNat 64 (8 * i))) n
  registers : ∀ r : GPR, r ≠ .rcx → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + BitVec.ofNat 64 (((RCX.copies shape n).map Instr.len).sum)
  live : t.ms = none

theorem RCX.one_word (shape : RCX.CopyLayout) (s : Cpu) (i : Nat) (live : s.ms = none) :
    execute (RCX.copyAt shape i) s =
      {s with
        mem := s.mem.writeSize .q ((RCX.destination shape s).base + BitVec.ofNat 64 (8 * i))
          (s.mem.readSize .q ((RCX.source shape s).base + BitVec.ofNat 64 (8 * i)))
        regs := s.regs.set .rcx (s.mem.readSize .q ((RCX.source shape s).base + BitVec.ofNat 64 (8 * i)))
        rip := s.rip + BitVec.ofNat 64 (shape.loadWidth i + shape.storeWidth i)} := by
  simp only [RCX.copyAt, RCX.copyWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, fromReg, Regs.get_set_ne, Ne.symm shape.notTarget, Value.writeView,
    q_trunc, RCX.source, RCX.destination, BitVec.ofNat_add, BitVec.add_assoc]

theorem RCX.copy_prefix (shape : RCX.CopyLayout) (s : Cpu) (n : Nat) (fits : n ≤ 12) (live : s.ms = none)
    (src : (RCX.source shape s).Valid) (dst : (RCX.destination shape s).Valid)
    (apart : (RCX.destination shape s).Disjoint (RCX.source shape s)) :
    RCX.Copied shape s (execute (RCX.copies shape n) s) n := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl, by simp [RCX.copies, execute], live⟩
  | succ n ih =>
    have first := ih (by omega)
    let a := execute (RCX.copies shape n) s
    let b := execute (RCX.copyAt shape n) a
    have srcBase : RCX.source shape a = RCX.source shape s := by
      unfold RCX.source
      have addr : a.regs.get shape.fromReg = s.regs.get shape.fromReg :=
        first.registers _ shape.notSource
      rw [addr]
    have dstBase : RCX.destination shape a = RCX.destination shape s := by
      unfold RCX.destination
      have addr : a.regs.get shape.toReg = s.regs.get shape.toReg :=
        first.registers _ shape.notTarget
      rw [addr]
    have last := (show b = _ from RCX.one_word shape a n first.live)
    have stable : (byteView a.mem).read64 ((RCX.source shape s).base + BitVec.ofNat 64 (8 * n)) =
        (byteView s.mem).read64 ((RCX.source shape s).base + BitVec.ofNat 64 (8 * n)) := by
      rw [first.memory]
      apply read64_eq_of_cells
      intro j
      have inside : (RCX.source shape s).Contains
          ((RCX.source shape s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ src _ (by change 8 * n + j.val < 96; omega)
      have outside : ¬(RCX.destination shape s).Contains
          ((RCX.source shape s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val) :=
        fun hit => apart _ ⟨hit, inside⟩
      have dist := caller_outside_delta _ dst _ outside
      change 96 ≤ _ at dist
      exact writeWords_outside _ _ _ n _ (by omega)
    have extended : RCX.copies shape (n + 1) = RCX.copies shape n ++ RCX.copyAt shape n := by
      rw [RCX.copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rfl
    have executed : execute (RCX.copies shape (n + 1)) s = b := by rw [extended, execute_append]
    rw [executed]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change byteView b.mem = _
      rw [last, dstBase, srcBase, byteView_write64, byteView_read64, stable, first.memory]
      rfl
    · intro r h
      change b.regs.get r = _
      rw [last]
      exact (Regs.get_set_ne _ _ _ _ (Ne.symm h)).trans (first.registers _ h)
    · change b.rip = _
      rw [last]
      change a.rip + BitVec.ofNat 64 (shape.loadWidth n + shape.storeWidth n) = _
      rw [first.pc, extended, List.map_append, List.sum_append]
      simp only [RCX.copyAt, RCX.copyWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        BitVec.ofNat_add, BitVec.add_assoc]
    · change b.ms = none
      rw [last]
      exact first.live

theorem RCX.copied_outside {shape : RCX.CopyLayout} {s t : Cpu} (copy : RCX.Copied shape s t 12)
    (valid : (RCX.destination shape s).Valid) {p : Val} (outside : ¬(RCX.destination shape s).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  rw [copy.memory]
  exact writeWords_outside _ _ _ 12 p (caller_outside_delta _ valid p outside)

theorem RCX.copied_word (shape : RCX.CopyLayout) (s t : Cpu) {n : Nat} (copy : RCX.Copied shape s t n)
    (i : Nat) (within : i < n) (fits : n ≤ 12) :
    (byteView t.mem).read64 ((RCX.destination shape t).base + BitVec.ofNat 64 (8 * i)) =
      (byteView s.mem).read64 ((RCX.source shape s).base + BitVec.ofNat 64 (8 * i)) := by
  have target : RCX.destination shape t = RCX.destination shape s := by simp [RCX.destination, copy.registers _ shape.notTarget]
  rw [target, copy.memory]
  exact writeWords_word _ _ _ n i within (by omega)

theorem RCX.copied_limbs (shape : RCX.CopyLayout) (s t : Cpu) (copy : RCX.Copied shape s t 12) (i : Fin 3) :
    readLimbs (byteView t.mem) ((RCX.destination shape t).base + BitVec.ofNat 64 (32 * i.val)) =
      readLimbs (byteView s.mem) ((RCX.source shape s).base + BitVec.ofNat 64 (32 * i.val)) := by
  have fits (j : Nat) (limb : j < 4) : 4 * i.val + j < 12 := by omega
  have word (j : Nat) (limb : j < 4) :=
    RCX.copied_word shape s t copy (4 * i.val + j) (fits j limb) (by decide)
  have offset (j : Nat) : 8 * (4 * i.val + j) = 32 * i.val + 8 * j := by omega
  have first := word 0 (by decide)
  have second := word 1 (by decide)
  have third := word 2 (by decide)
  have fourth := word 3 (by decide)
  rw [offset] at first second third fourth
  unfold readLimbs
  simp only [Nat.mul_zero, Nat.add_zero] at first
  rw [first]
  have secondOff : BitVec.ofNat 64 (32 * i.val + 8 * 1) =
      BitVec.ofNat 64 (32 * i.val) + 8#64 := by rw [BitVec.ofNat_add]
  have thirdOff : BitVec.ofNat 64 (32 * i.val + 8 * 2) =
      BitVec.ofNat 64 (32 * i.val) + 16#64 := by rw [BitVec.ofNat_add]
  have fourthOff : BitVec.ofNat 64 (32 * i.val + 8 * 3) =
      BitVec.ofNat 64 (32 * i.val) + 24#64 := by rw [BitVec.ofNat_add]
  rw [secondOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at second
  rw [thirdOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at third
  rw [fourthOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at fourth
  rw [second, third, fourth]

end Crypto.P256.PointAdd.X86_64
