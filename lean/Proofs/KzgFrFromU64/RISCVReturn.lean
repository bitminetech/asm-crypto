import Proofs.KzgFrFromU64.RISCVMemory

namespace Crypto.Kzg.FrFromU64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (toLE ofLE)

def restoreLoads (slots : List (Reg × Nat)) : List Op :=
  slots.map (fun (r, i) => scalar (.load .double r 2 (BitVec.ofNat 64 (32 + 8 * i))) 2)

private def loadWord (s : CPU) (stack : Addr) (memory : Arm64.Memory) (slot : Reg × Nat) : CPU :=
  s.put slot.1 (memory.read64 (stack + BitVec.ofNat 64 (32 + 8 * slot.2)))

def restoredWords (s : CPU) : CPU := saved.zipIdx.foldl (fun state => loadWord state (s.reg 2#5) s.mem) s

private theorem reload_advance (slots : List (Reg × Nat)) (s : CPU)
    (stack : Addr) (memory : Arm64.Memory) (width : Nat) :
    slots.foldl (fun state => loadWord state stack memory) (s.advance width) =
      (slots.foldl (fun state => loadWord state stack memory) s).advance width := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    change rest.foldl (fun state => loadWord state stack memory) ((loadWord s stack memory slot).advance width) = _
    exact ih _

private theorem read_slots (s : CPU) (slots : List (Reg × Nat)) (notStack : ∀ item ∈ slots, item.1 ≠ 2#5) :
    execute (restoreLoads slots) s =
      {(slots.foldl (fun state => loadWord state (s.reg 2#5) s.mem) s) with
        pc := s.pc + BitVec.ofNat 64 (2 * slots.length)} := by
  induction slots generalizing s with
  | nil =>
    change s = {s with pc := s.pc + 0#64}
    rw [BitVec.add_zero]
  | cons slot rest ih =>
    let next := loadWord s (s.reg 2#5) s.mem slot
    let advanced := next.advance 2
    have sameStack : advanced.reg 2#5 = s.reg 2#5 := by
      simp only [advanced, next, loadWord, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
      exact if_neg (Ne.symm (notStack slot List.mem_cons_self))
    change execute (restoreLoads rest) advanced = _
    rw [ih _ (fun item inTail => notStack item (List.mem_cons_of_mem _ inTail)), sameStack]
    have sameMemory : advanced.mem = s.mem := rfl
    rw [sameMemory]
    change {(rest.foldl (fun state => loadWord state (s.reg 2#5) s.mem) (next.advance 2)) with
      pc := advanced.pc + BitVec.ofNat 64 (2 * rest.length)} = _
    rw [reload_advance]
    change {(rest.foldl (fun state => loadWord state (s.reg 2#5) s.mem) next) with
      pc := s.pc + 2#64 + BitVec.ofNat 64 (2 * rest.length)} = _
    simp only [List.foldl_cons, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * rest.length))]


def afterFrame (s : CPU) : CPU :=
  {(restoredWords s).put 2#5 (s.reg 2#5 + 144#64) with pc := s.mem.read64 (s.reg 2#5 + 32#64) &&& (-2#64)}

-- The two final steps use the restored return link and the original frame base.
set_option maxRecDepth 8192 in
theorem frame_exit (s : CPU) : execute epilogue s = afterFrame s := by
  change execute (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 144) 2, scalar .ret 2]) s = _
  rw [execute_append, read_slots s _ (by decide +kernel)]
  simp (config := {decide := true}) [execute, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, restoredWords, afterFrame,
    saved, loadWord, CPU.reg, CPU.put, CPU.advance]

private theorem frame_projection (s : CPU) (sp pc : Addr) :
    ({s.put 2#5 sp with pc} : CPU).mem = s.mem := rfl

set_option maxRecDepth 8192 in
theorem after_frame_memory (s : CPU) : (afterFrame s).mem = s.mem := by
  have preserve (slots : List (Reg × Nat)) (t : CPU) :
      (slots.foldl (fun state => loadWord state (s.reg 2#5) s.mem) t).mem = t.mem := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot tail ih => exact ih (loadWord t (s.reg 2#5) s.mem slot)
  have writtenMemory : (restoredWords s).mem = s.mem := preserve saved.zipIdx s
  have projected : (afterFrame s).mem = (restoredWords s).mem :=
    frame_projection (restoredWords s) (s.reg 2#5 + 144#64) (s.mem.read64 (s.reg 2#5 + 32#64) &&& (-2#64))
  exact projected.trans writtenMemory

def savedReg (i : Fin 13) : Reg := saved[i.val]?.getD 0#5

theorem saved_register_restored (s : CPU) (i : Fin 13) :
    (afterFrame s).reg (savedReg i) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i.val)) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp (config := {decide := true}) [afterFrame, restoredWords, savedReg,
    saved, loadWord, CPU.reg, CPU.put]

theorem restored_stack (s : CPU) : (afterFrame s).reg 2#5 = s.reg 2#5 + 144#64 := by
  unfold afterFrame
  change ((restoredWords s).put 2#5 _).reg 2#5 = _
  simp (config := {decide := true})

theorem frame_held (s : CPU) (i : Fin 13) :
    i.val < 13 ∧ savedReg i ≠ 2#5 := by
  have allowed : ∀ j : Fin 13, savedReg j ≠ 2#5 := by decide +kernel
  exact ⟨i.isLt, allowed i⟩

def multiplied (s : CPU) := execute Crypto.Kzg.FrMul.RISCV64.program (called s)

theorem Invocation.native_mul {base : Addr} (c : Invocation base) :
    ∃ output : Words, Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) output :=
  Crypto.Kzg.FrMul.RISCV64.serial_effect _ c.multiply_inputs

theorem Invocation.mul_pc {base : Addr} (c : Invocation base) (w : Words)
    (h : Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (multiplied c.cpu).pc = continueAt base := by
  have pc : (multiplied c.cpu).pc = (called c.cpu).reg 1#5 &&& ~~~(1 : Addr) := h.pc
  rw [pc, (prepared c).link]
  apply align_link
  unfold continueAt
  rw [BitVec.toNat_add]
  have even := c.codeAlign
  change (base.toNat + 56) % (2^64) % 2 = 0
  omega

def reported (s : CPU) : CPU := (s.put 10#5 0).advance 2

theorem report_effect (s : CPU) : zeroStatus.step s = reported s := by
  simp [zeroStatus, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg, CPU.put, CPU.advance, reported]

theorem reported_stack (s : CPU) : (reported s).reg 2#5 = s.reg 2#5 := by
  simp [reported, CPU.reg, CPU.advance, CPU.put]

theorem reported_memory (s : CPU) : (reported s).mem = s.mem := rfl

theorem return_status (s : CPU) : (afterFrame (reported s)).reg 10#5 = 0 := by
  simp [afterFrame, restoredWords, saved, loadWord, CPU.reg, CPU.put, CPU.advance, reported]

def finished (s : CPU) : CPU := execute afterCall (multiplied s)

theorem finished_shape (s : CPU) : finished s = afterFrame (reported (multiplied s)) := by
  have split : afterCall = [zeroStatus] ++ epilogue := rfl
  unfold finished
  rw [split, execute_append]
  change execute epilogue (zeroStatus.step (multiplied s)) = _
  rw [report_effect, frame_exit]

theorem Invocation.finished_memory {base : Addr} (c : Invocation base) :
    (finished c.cpu).mem = (multiplied c.cpu).mem := by
  rw [finished_shape, after_frame_memory, reported_memory]

theorem Invocation.finished_sp {base : Addr} (c : Invocation base) (w : Words)
    (h : Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (finished c.cpu).reg 2#5 = c.cpu.reg 2#5 := by
  have sp : (multiplied c.cpu).reg 2#5 = (called c.cpu).reg 2#5 := h.stack
  rw [finished_shape, restored_stack, reported_stack, sp, (prepared c).sp, frameBase, BitVec.sub_add_cancel]

end Crypto.Kzg.FrFromU64.RISCV64
