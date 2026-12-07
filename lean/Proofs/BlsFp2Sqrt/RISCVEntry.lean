import Proofs.BlsFp2Sqrt.RISCVSegments

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance reg_write reg_zero
  pc_put pc_write pc_advance memory_put memory_write memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar)
set_option maxRecDepth 16000

def addImmediate (dst src : Reg) (offset : Addr) (width : Nat) : Op :=
  .core (scalar (.addi dst src offset) width)

def storeSlot (src : Reg) (offset : Addr) : Op :=
  .core (scalar (.store .double src 2 offset) 2)

def savedSlots : List (Addr × Reg) :=
  [(192, 1), (200, 8), (208, 9), (216, 18), (224, 19), (232, 20), (240, 21),
   (248, 22), (256, 23), (264, 24), (272, 25), (280, 26), (288, 27)]

def captureTail : List Op :=
  [move 9 11, move 18 10, .core (scalar (.auipc 21 32768#64) 4),
    addImmediate 21 21 1680#64 4]

def savePacket (slots : List (Addr × Reg)) : List Op :=
  slots.map (fun (off, r) => storeSlot r off)

def capture : List Op := [addImmediate 2 2 (-304#64) 2] ++ savePacket savedSlots ++ captureTail

theorem capture_code : checkFragment riscvInstructions 0 capture = true := by decide +kernel

def writeSaves (original : CPU) (sp : Addr) (slots : List (Addr × Reg)) : Arm64.Memory :=
  slots.foldl (fun mem (off, r) => mem.write64 (sp + off) (original.reg r)) original.mem

def capturedMemory (s : CPU) : Arm64.Memory := writeSaves s (workArea s).base savedSlots

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = (workArea s).base
  input : t.reg 18#5 = s.reg 10#5
  output : t.reg 9#5 = s.reg 11#5
  exponent : t.reg 21#5 = (exponentArea s.pc).base
  pc : t.pc = s.pc + 40#64
  memory : t.mem = capturedMemory s

private theorem step_add (s : CPU) (a b : Reg) :
    (move a b).step s = (s.advance 2).put a (s.reg b) := by
  change (s.advance 2).put a (s.reg 0 + s.reg b) = _
  rw [reg_zero]
  exact congrArg ((s.advance 2).put a) (BitVec.zero_add (s.reg b))

theorem step_addi (s : CPU) (a b : Reg) (imm : Addr) (n : Nat) :
    (addImmediate a b imm n).step s = (s.advance n).put a (s.reg b + imm) := rfl

private theorem step_auipc (s : CPU) :
    (Op.core (scalar (.auipc 21 32768#64) 4)).step s =
      (s.advance 4).put 21 (s.pc + 32768#64) := rfl

theorem step_store (s : CPU) (r : Reg) (off : Addr) :
    (storeSlot r off).step s = (s.advance 2).write (s.mem.write64 (s.reg 2 + off) (s.reg r)) := rfl

private theorem save_packet_effect (s : CPU) (slots : List (Addr × Reg)) :
    let after := runDecoded (savePacket slots) s
    (∀ r, after.reg r = s.reg r) ∧
      after.pc = s.pc + BitVec.ofNat 64 (2 * slots.length) ∧
      after.mem = writeSaves s (s.reg 2) slots := by
  induction slots generalizing s with
  | nil => exact ⟨fun _ => rfl, (BitVec.add_zero s.pc).symm, rfl⟩
  | cons entry slots ih =>
    obtain ⟨off,r⟩ := entry
    let next := (s.advance 2).write (s.mem.write64 (s.reg 2 + off) (s.reg r))
    have registers (reg : Reg) : next.reg reg = s.reg reg := by simp [next, reg_write, reg_advance]
    have nextPc : next.pc = s.pc + 2#64 := by simp [next, pc_write, pc_advance]
    have ran : runDecoded (savePacket ((off,r)::slots)) s = runDecoded (savePacket slots) next := by
      change runDecoded (savePacket slots) ((storeSlot r off).step s) = _
      rw [step_store]
    obtain ⟨regs, pc, mem⟩ := ih next
    refine ⟨fun reg => ?_, ?_, ?_⟩
    · change (runDecoded (savePacket ((off,r)::slots)) s).reg reg = s.reg reg
      rw [ran, regs, registers]
    · change (runDecoded (savePacket ((off,r)::slots)) s).pc = s.pc + BitVec.ofNat 64 (2 * (slots.length+1))
      rw [ran, pc, nextPc, BitVec.add_assoc, Nat.mul_add, ← BitVec.ofNat_add]
      congr 2
      omega
    · change (runDecoded (savePacket ((off,r)::slots)) s).mem = _
      rw [ran, mem]
      unfold writeSaves
      rw [List.foldl_cons, registers]
      simp only [next, memory_write, memory_advance, registers]

private theorem tail_effect (s : CPU) :
    let out := runDecoded captureTail s
    out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 10 ∧ out.reg 9 = s.reg 11 ∧
      out.reg 21 = s.pc + (4#64 + 32768#64 + 1680#64) ∧
      out.pc = s.pc + 12#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) only [captureTail, runDecoded, List.foldl_cons, List.foldl_nil,
    step_add, step_addi, step_auipc, reg_put, reg_advance, pc_put, pc_advance, memory_put, memory_advance,
    if_pos, if_neg, BitVec.add_assoc, true_and]
  exact ⟨rfl, rfl, trivial⟩

private theorem fold_congr {α β : Type} (ops : List α) (acc : β) (f g : β → α → β)
    (matchStep : ∀ op ∈ ops, ∀ a, f a op = g a op) :
    ops.foldl f acc = ops.foldl g acc := by
  induction ops generalizing acc with
  | nil => rfl
  | cons h t ih =>
    rw [List.foldl_cons, List.foldl_cons, matchStep h (List.mem_cons_self)]
    exact ih _ (fun op hit => matchStep op (List.mem_cons_of_mem h hit))

set_option maxHeartbeats 4000000 in
theorem capture_effect (s : CPU) : Captured s (runDecoded capture s) := by
  let lowered := (s.advance 2).put 2 (s.reg 2 + (-304#64))
  let saved := runDecoded (savePacket savedSlots) lowered
  have run : runDecoded capture s = runDecoded captureTail saved := by
    unfold capture
    rw [Crypto.AES128CTR.RISCV64.run_append, Crypto.AES128CTR.RISCV64.run_append]
    change runDecoded captureTail (runDecoded (savePacket savedSlots) ((addImmediate 2 2 (-304#64) 2).step s)) = _
    rw [step_addi]
  obtain ⟨savedRegs, savedPC, savedMem⟩ := save_packet_effect lowered savedSlots
  change (∀ r, saved.reg r = lowered.reg r) at savedRegs
  change saved.pc = lowered.pc + 26#64 at savedPC
  change saved.mem = writeSaves lowered (lowered.reg 2) savedSlots at savedMem
  obtain ⟨sp, inp, out, exp, pc, mem⟩ := tail_effect saved
  have work : lowered.reg 2 = (workArea s).base := by
    simp [lowered, reg_put, reg_advance, work_address, BitVec.sub_eq_add_neg]
  have lastPC : saved.pc = s.pc + 28#64 := by
    rw [savedPC]
    change (s.pc + 2#64) + 26#64 = _
    rw [BitVec.add_assoc]
    rfl
  have lowerRegs (r : Reg) (diff : r ≠ 2) : lowered.reg r = s.reg r := by
    by_cases zero : r = 0
    · subst r; rw [reg_zero, reg_zero]
    · simp only [lowered, reg_put, reg_advance, if_neg diff, if_neg zero]
  have memory : writeSaves lowered (workArea s).base savedSlots =
      writeSaves s (workArea s).base savedSlots := by
    unfold writeSaves
    rw [show lowered.mem = s.mem from rfl]
    apply fold_congr
    intro a h store
    obtain ⟨off, r⟩ := a
    change store.write64 ((workArea s).base + off) (lowered.reg r) = _
    rw [lowerRegs r]
    intro eq
    subst r
    simp [savedSlots] at h
  rw [run]
  refine ⟨sp.trans ((savedRegs _).trans work), inp.trans ((savedRegs _).trans (lowerRegs _ (by decide))),
    out.trans ((savedRegs _).trans (lowerRegs _ (by decide))), ?_, ?_, ?_⟩
  · change (runDecoded captureTail saved).reg 21 = _
    rw [exp, lastPC, BitVec.add_assoc]
    rfl
  · rw [pc, lastPC, BitVec.add_assoc]
    rfl
  · rw [mem, savedMem, work]
    exact memory

end Crypto.BlsFp2Sqrt.RISCV64
