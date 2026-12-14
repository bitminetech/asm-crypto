import Proofs.AES128CTR.RISCV64MixKey

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (region_store_delta)

private def scalar (op : Crypto.RISCV64.Op) : Op := .core (Crypto.Poly1305.RISCV64.scalar op 2)

def mixSavedRegister (i : Fin 6) : Reg := (#v[8#5, 9#5, 18#5, 19#5, 20#5, 21#5]).get i

def mixStack (s : CPU) : BitVec 64 := s.reg 2#5 - 112#64
def mixSaveBase (s : CPU) : BitVec 64 := mixStack s + 64#64

def mixSaveMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (mixSaveBase s) (fun i => s.reg (mixSavedRegister (Fin.ofNat 6 i))) 6

private def mixSavedRegisters : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def mixReserve : Op := scalar (.addi 2 2 (-112#64))
private def mixPush (i : Fin 6) : Op :=
  scalar (.store .double (mixSavedRegister i) 2 (BitVec.ofNat 64 (64 + 8 * i.val)))

def mixSaveCode : List Op := mixReserve :: mixSavedRegisters.map mixPush

def mixRestoreCode : List Op :=
  mixSavedRegisters.map (fun i =>
    scalar (.load .double (mixSavedRegister i) 2 (BitVec.ofNat 64 (64 + 8 * i.val)))) ++
  [scalar (.addi 10 0 0), scalar (.addi 2 2 112#64), scalar .ret]

set_option maxRecDepth 8192 in
theorem mix_frame_code_bound :
    ((mixInstructions.drop 1).take 7).mapM decodeChunk = some mixSaveCode ∧
    ((mixInstructions.drop 1).drop 172).mapM decodeChunk = some mixRestoreCode := by
  decide +kernel

private def mixPushMemory (s : CPU) (m : Crypto.RISCV64.Memory) (i : Fin 6) : Crypto.RISCV64.Memory :=
  m.write64 (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i.val)) (s.reg (mixSavedRegister i))

private theorem mix_push_effect (s : CPU) (i : Fin 6) :
    (mixPush i).step s = (s.advance 2).write (mixPushMemory s s.mem i) := by
  simp only [mixPush, mixPushMemory, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

private theorem mix_saved_sequence (s : CPU) (indices : List (Fin 6)) :
    let out := runDecoded (indices.map mixPush) s
    out.mem = indices.foldl (mixPushMemory s) s.mem ∧ out.regs = s.regs ∧
    out.pc = s.pc + BitVec.ofNat 64 (2 * indices.length) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := (mixPush i).step s
    have op : next = (s.advance 2).write (mixPushMemory s s.mem i) := mix_push_effect s i
    obtain ⟨memory, regs, pc⟩ := ih next
    have kept : next.regs = s.regs := by rw [op]; rfl
    have cursor : next.pc = s.pc + 2#64 := congrArg CPU.pc op
    change (runDecoded (tail.map mixPush) next).mem = _ ∧
      (runDecoded (tail.map mixPush) next).regs = _ ∧ (runDecoded (tail.map mixPush) next).pc = _
    refine ⟨?_, regs.trans kept, ?_⟩
    · have stores : mixPushMemory next = mixPushMemory s := by
        funext m j
        unfold mixPushMemory Crypto.RISCV64.CPU.reg
        rw [kept]
      rw [memory, stores, show next.mem = _ from congrArg CPU.mem op]
      rfl
    · rw [pc, cursor, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * tail.length), BitVec.ofNat_add, BitVec.add_assoc]

private theorem mix_prologue_shape (s : CPU) :
    runDecoded mixSaveCode s = runDecoded (mixSavedRegisters.map mixPush) ((s.advance 2).put 2#5 (mixStack s)) := by
  simp only [mixSaveCode, runDecoded, List.foldl_cons]
  have reserved : mixReserve.step s = (s.advance 2).put 2#5 (s.reg 2#5 + (-112#64)) := rfl
  rw [reserved, mixStack, BitVec.sub_eq_add_neg]

private theorem mix_save_writes (s : CPU) (prepared : CPU) (mem : prepared.mem = s.mem)
    (stack : prepared.reg 2#5 = mixStack s) (regs : ∀ r, r ≠ 2#5 → prepared.reg r = s.reg r) :
    mixSavedRegisters.foldl (mixPushMemory prepared) prepared.mem = mixSaveMemory s := by
  have value (i : Fin 6) : prepared.reg (mixSavedRegister i) = s.reg (mixSavedRegister i) :=
    regs _ (by fin_cases i <;> decide +kernel)
  simp only [mixSavedRegisters, List.foldl_cons, List.foldl_nil, mixPushMemory, stack, value, mem,
    mixSaveMemory, mixSaveBase, writeWords]
  rfl

set_option maxRecDepth 8192 in
theorem mix_save_effect (s : CPU) :
    let out := runDecoded mixSaveCode s
    out.mem = mixSaveMemory s ∧ out.pc = s.pc + 14#64 ∧ out.reg 2#5 = mixStack s ∧
    (∀ r, r ≠ 2#5 → out.reg r = s.reg r) := by
  let ready := (s.advance 2).put 2#5 (mixStack s)
  obtain ⟨memory, saved, pc⟩ := mix_saved_sequence ready mixSavedRegisters
  have sp : ready.reg 2#5 = mixStack s := by
    dsimp only [ready]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have regs (r : Reg) (apart : r ≠ 2#5) : ready.reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r
      rfl
    · dsimp only [ready]
      rw [Crypto.RISCV64.reg_put, if_neg (show r ≠ (0 : Reg) from zero), if_neg apart]
      rfl
  have unchanged (r : Reg) : (runDecoded (mixSavedRegisters.map mixPush) ready).reg r = ready.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [saved]
  dsimp only
  rw [mix_prologue_shape]
  refine ⟨memory.trans (mix_save_writes s ready rfl sp regs), ?_, (unchanged _).trans sp,
    fun r apart => (unchanged r).trans (regs r apart)⟩
  rw [pc]
  change s.pc + 2#64 + 12#64 = _
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem mix_restore_effect (s : CPU) :
    let out := runDecoded mixRestoreCode s
    out.mem = s.mem ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧
    out.reg 2#5 = s.reg 2#5 + 112#64 ∧
    (∀ r, r ≠ 2#5 → r ≠ 10#5 → (∀ i, r ≠ mixSavedRegister i) → out.reg r = s.reg r) ∧
    out.reg 10#5 = 0#64 ∧
    (∀ i, out.reg (mixSavedRegister i) = s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i.val))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_4 =>
    intro r sp result files
    by_cases zero : r = 0#5
    · subst r
      rfl
    · have preserves := fun i => files i
      have s0 : r ≠ 8#5 := preserves 0
      have s1 : r ≠ 9#5 := preserves 1
      have s2 : r ≠ 18#5 := preserves 2
      have s3 : r ≠ 19#5 := preserves 3
      have s4 : r ≠ 20#5 := preserves 4
      have s5 : r ≠ 21#5 := preserves 5
      have away (n : Nat) (bound : n < 32) (h : r ≠ BitVec.ofNat 5 n) : n ≠ r.toNat := by
        intro eq
        apply h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, eq]
      simp [mixRestoreCode, mixSavedRegisters, mixSavedRegister, Vector.get, runDecoded, scalar, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
        Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, zero,
        away 2 (by decide) sp, away 10 (by decide) result, away 8 (by decide) s0, away 9 (by decide) s1, away 18 (by decide) s2,
        away 19 (by decide) s3, away 20 (by decide) s4, away 21 (by decide) s5]
  all_goals try (intro i; fin_cases i)
  all_goals
    simp (config := {decide := true}) [mixRestoreCode, mixSavedRegisters, mixSavedRegister, Vector.get,
      runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Width.load, Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]

theorem mix_saved_word (s : CPU) (i : Fin 6) :
    (mixSaveMemory s).read64 (mixStack s + BitVec.ofNat 64 (64 + 8 * i.val)) = s.reg (mixSavedRegister i) := by
  rw [mixSaveMemory, BitVec.ofNat_add, ← BitVec.add_assoc]
  have observed := writeWords_word s.mem (mixSaveBase s)
    (fun j => s.reg (mixSavedRegister (Fin.ofNat 6 j))) 6 i.val i.isLt (by decide)
  dsimp only at observed
  rw [show Fin.ofNat 6 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at observed
  exact observed

theorem mix_save_outside (s : CPU) (p : BitVec 64) (away : 48 ≤ (p - mixSaveBase s).toNat) :
    (mixSaveMemory s).cells p = s.mem.cells p := writeWords_outside _ _ _ _ _ away

end Crypto.AES128CTR.RISCV64
