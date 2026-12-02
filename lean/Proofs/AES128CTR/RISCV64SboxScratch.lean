import Proofs.AES128CTR.RISCV64Sbox
import Proofs.AES128CTR.RISCV64BitsliceIO
import Proofs.AES128CTR.ARM64SboxMemory

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Memory Reg)
open Crypto.HMACSHA256.ARM64 (writeWords)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

private def registerToSave (result : Bool) (i : Fin 8) : Reg :=
  if result then resultReg i else inputReg i

def sboxSlot (slot : Fin 4) : Nat := 64 * slot.val

def sboxSlotBase (s : CPU) (slot : Fin 4) : BitVec 64 := s.reg 2#5 + BitVec.ofNat 64 (sboxSlot slot)

def sboxSlotPlanes (s : CPU) (slot : Fin 4) : Planes 64 :=
  fun i => s.mem.read64 (sboxSlotBase s slot + BitVec.ofNat 64 (8 * i.val))

private def storeLane (result : Bool) (slot : Fin 4) (i : Fin 8) : Op :=
  scalar (.store .double (registerToSave result i) 2#5 (BitVec.ofNat 64 (sboxSlot slot + 8 * i.val))) 2

def saveSboxCode (result : Bool) (slot : Fin 4) : List Op := (List.finRange 8).map (storeLane result slot)

def copySboxResultCode : List Op :=
  (List.finRange 8).map fun i => scalar (.add (inputReg i) 0#5 (resultReg i)) 2

def multiplyPrep (slot : Fin 4) : List Op :=
  (List.finRange 8).map (fun i => scalar (.addi (resultReg i) 0#5 0#64) 2) ++
    [if slot = 0 then scalar (.add 14#5 0#5 2#5) 2
      else scalar (.addi 14#5 2#5 (BitVec.ofNat 64 (sboxSlot slot))) 2,
      scalar (.addi 13#5 0#5 56#64) 4]

set_option maxRecDepth 8192 in
theorem save_sbox_bound (slot : Fin 4) :
    let start := (#v[17, 38, 93, 143] : Vector Nat 4).get slot
    ((sboxInstructions.drop start).take 8).mapM decodeChunk = some (saveSboxCode (slot != 0) slot) := by
  fin_cases slot <;> decide +kernel

set_option maxRecDepth 8192 in
theorem copy_sbox_result_bound (site : Fin 10) :
    let start := (#v[46, 101, 122, 151, 198, 219, 240, 261, 282, 329] : Vector Nat 10).get site
    ((sboxInstructions.drop start).take 8).mapM decodeChunk = some copySboxResultCode := by
  fin_cases site <;> decide +kernel

set_option maxRecDepth 8192 in
theorem multiply_prep_bound (site : Fin 4) :
    let start := (#v[54, 159, 290, 337] : Vector Nat 4).get site
    let slot := (#v[(0 : Fin 4), 2, 3, 1]).get site
    ((sboxInstructions.drop start).take 10).mapM decodeChunk = some (multiplyPrep slot) := by
  fin_cases site <;> decide +kernel

private theorem store_lane_step (s : CPU) (result : Bool) (slot : Fin 4) (i : Fin 8) :
    (storeLane result slot i).step s =
      (s.advance 2).write (s.mem.write64 (sboxSlotBase s slot + BitVec.ofNat 64 (8 * i.val))
        (s.reg (registerToSave result i))) := by
  simp only [storeLane, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, sboxSlotBase, BitVec.ofNat_add, BitVec.add_assoc]

private theorem store_lane_fold (s : CPU) (result : Bool) (slot : Fin 4) (indices : List (Fin 8)) :
    let out := runDecoded (indices.map (storeLane result slot)) s
    out.mem = writeLanes s.mem (sboxSlotBase s slot) (fun i => s.reg (registerToSave result i)) indices ∧
      out.regs = s.regs ∧ out.pc = s.pc + BitVec.ofNat 64 (2 * indices.length) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, (BitVec.add_zero _).symm⟩
  | cons i rest ih =>
    let next := (storeLane result slot i).step s
    have step := store_lane_step s result slot i
    have mem : next.mem = s.mem.write64 (sboxSlotBase s slot + BitVec.ofNat 64 (8 * i.val))
        (s.reg (registerToSave result i)) := congrArg CPU.mem step
    have values (r : Reg) : next.reg r = s.reg r := by unfold next; rw [step]; rfl
    have regs : next.regs = s.regs := by unfold next; rw [step]; rfl
    have cursor : next.pc = s.pc + 2#64 := congrArg CPU.pc step
    obtain ⟨memory, kept, pc⟩ := ih next
    simp only [List.map_cons, runDecoded, List.foldl_cons]
    refine ⟨?_, kept.trans regs, ?_⟩
    · change (runDecoded (rest.map (storeLane result slot)) next).mem = _
      have base : sboxSlotBase next slot = sboxSlotBase s slot := by unfold sboxSlotBase; rw [values]
      have lanes : (fun i => next.reg (registerToSave result i)) =
          fun i => s.reg (registerToSave result i) := funext fun i => values _
      rw [memory, mem, base, lanes]
      rfl
    · change (runDecoded (rest.map (storeLane result slot)) next).pc = _
      rw [pc, cursor, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * rest.length),
        BitVec.ofNat_add, BitVec.add_assoc]

theorem save_sbox_effect (s : CPU) (result : Bool) (slot : Fin 4) :
    let out := runDecoded (saveSboxCode result slot) s
    out.mem = writeLanes s.mem (sboxSlotBase s slot)
      (if result then squareOutputs s else squareInputs s) (List.finRange 8) ∧
      out.regs = s.regs ∧ out.pc = s.pc + 16#64 := by
  obtain ⟨mem, regs, pc⟩ := store_lane_fold s result slot (List.finRange 8)
  refine ⟨?_, regs, pc⟩
  cases result <;> exact mem

theorem write_lanes_agree (m : Memory) (base : BitVec 64) (planes : Planes 64) :
    writeLanes m base planes (List.finRange 8) = writeWords m base (fun i => planes (Fin.ofNat 8 i)) 8 := by
  have indices : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  rw [indices]
  rfl

theorem save_sbox_slots (s : CPU) (slot : Fin 4) (useResult : Bool) :
    let out := runDecoded (saveSboxCode useResult slot) s
    (fun other => sboxSlotPlanes out other) = Function.update (sboxSlotPlanes s) slot
      (if useResult then squareOutputs s else squareInputs s) := by
  let out := runDecoded (saveSboxCode useResult slot) s
  obtain ⟨data, regs, _⟩ := save_sbox_effect s useResult slot
  have stack : out.reg 2#5 = s.reg 2#5 := by
    unfold Crypto.RISCV64.CPU.reg
    rw [regs]
  have memory : out.mem = Crypto.AES128CTR.ARM64.writeSboxSlot s.mem (s.reg 2#5) slot
      (if useResult then squareOutputs s else squareInputs s) := by
    rw [data, write_lanes_agree]
    rfl
  funext other
  have slotRead : sboxSlotPlanes out other = Crypto.AES128CTR.ARM64.readSboxSlot out.mem (out.reg 2#5) other := rfl
  rw [slotRead, memory, stack]
  by_cases same : other = slot
  · subst other
    rw [Function.update_self, Crypto.AES128CTR.ARM64.read_sbox_slot_written]
  · rw [Function.update_of_ne same, Crypto.AES128CTR.ARM64.read_sbox_slot_other _ _ _ _ (Ne.symm same)]
    rfl

private def planeWrite (dst : Fin 8 → Reg) (values : Planes 64) (s : CPU) (i : Fin 8) : CPU :=
  (s.advance 2).put (dst i) (values i)

private theorem plane_write_frame (dst : Fin 8 → Reg) (values : Planes 64) (s : CPU)
    (indices : List (Fin 8)) :
    let out := indices.foldl (planeWrite dst values) s
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (2 * indices.length) ∧
      ∀ r, (∀ i : Fin 8, r ≠ dst i) → out.reg r = s.reg r := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, (BitVec.add_zero _).symm, fun _ _ => rfl⟩
  | cons i tail ih =>
    let first := planeWrite dst values s i
    obtain ⟨mem, pc, regs⟩ := ih first
    simp only [List.foldl_cons]
    refine ⟨mem, ?_, ?_⟩
    · rw [pc]
      have advance : first.pc = s.pc + 2#64 := rfl
      rw [advance, List.length_cons, Nat.mul_succ, Nat.add_comm (2 * tail.length),
        BitVec.ofNat_add, BitVec.add_assoc]
    · intro r apart
      apply (regs r apart).trans
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [first, planeWrite, zero, apart i]

private theorem plane_write_values (dst : Fin 8 → Reg) (nonzero : ∀ i, dst i ≠ 0#5)
    (injective : Function.Injective dst) (values : Planes 64) (s : CPU) (indices : List (Fin 8)) :
    ∀ i : Fin 8, (indices.foldl (planeWrite dst values) s).reg (dst i) =
      if i ∈ indices then values i else s.reg (dst i) := by
  induction indices generalizing s with
  | nil => intro i; rfl
  | cons i tail ih =>
    intro j
    simp only [List.foldl_cons, ih]
    by_cases rest : j ∈ tail
    · simp [rest]
    · by_cases same : j = i
      · subst j
        simp [rest, planeWrite, nonzero]
      · have apart : dst j ≠ dst i := fun e => same (injective e)
        simp [rest, same, planeWrite, nonzero, apart]

private theorem copied_planes (s : CPU) (indices : List (Fin 8)) :
    runDecoded (indices.map fun i => scalar (.add (inputReg i) 0#5 (resultReg i)) 2) s =
      indices.foldl (planeWrite inputReg (squareOutputs s)) s := by
  have regs : ∀ r i : Fin 8, resultReg r ≠ inputReg i := by decide +kernel
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    let next := planeWrite inputReg (squareOutputs s) s i
    have opcode : (scalar (.add (inputReg i) 0#5 (resultReg i)) 2).step s = next := by
      change (s.advance 2).put (inputReg i) (s.reg 0#5 + s.reg (resultReg i)) = next
      rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]
      rfl
    have invariant : squareOutputs next = squareOutputs s := by
      funext j
      change next.reg (resultReg j) = s.reg (resultReg j)
      have nonzero : ∀ j : Fin 8, resultReg j ≠ 0#5 := by decide +kernel
      simp only [next, planeWrite, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
        if_neg (show resultReg j ≠ (0 : Reg) from nonzero j), if_neg (regs j i)]
    simp only [List.map_cons, runDecoded, List.foldl_cons, opcode]
    change runDecoded (tail.map fun j => scalar (.add (inputReg j) 0#5 (resultReg j)) 2) next =
      tail.foldl (planeWrite inputReg (squareOutputs s)) next
    rw [ih, invariant]

theorem copy_sbox_result_effect (s : CPU) :
    let out := runDecoded copySboxResultCode s
    squareInputs out = squareOutputs s ∧ squareOutputs out = squareOutputs s ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.pc = s.pc + 16#64 := by
  dsimp only [copySboxResultCode]
  rw [copied_planes]
  obtain ⟨mem, pc, regs⟩ := plane_write_frame inputReg (squareOutputs s) s (List.finRange 8)
  have injective : ∀ i j : Fin 8, inputReg i = inputReg j → i = j := by decide +kernel
  have value := plane_write_values inputReg
    (show ∀ i : Fin 8, inputReg i ≠ 0#5 by decide +kernel)
    (fun _ _ same => injective _ _ same)
    (squareOutputs s) s (List.finRange 8)
  refine ⟨?_, ?_, mem, regs 2 (by decide +kernel), regs 10 (by decide +kernel), pc⟩
  · funext i
    exact (value i).trans (if_pos (List.mem_finRange i))
  · have apart : ∀ i j : Fin 8, resultReg i ≠ inputReg j := by decide +kernel
    exact funext fun i => regs _ (apart i)

private theorem zeroed_planes (s : CPU) (indices : List (Fin 8)) :
    runDecoded (indices.map fun i => scalar (.addi (resultReg i) 0#5 0#64) 2) s =
      indices.foldl (planeWrite resultReg (fun _ => 0)) s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have opcode : (scalar (.addi (resultReg i) 0#5 0#64) 2).step s = planeWrite resultReg (fun _ => 0) s i := by
      change (s.advance 2).put (resultReg i) (s.reg 0#5 + 0#64) = _
      rw [show s.reg 0#5 = 0#64 from rfl]
      rfl
    simp only [List.map_cons, runDecoded, List.foldl_cons, opcode]
    exact ih _

private theorem coefficient_setup (s : CPU) (slot : Fin 4) :
    (if slot = 0 then scalar (.add 14#5 0#5 2#5) 2
      else scalar (.addi 14#5 2#5 (BitVec.ofNat 64 (sboxSlot slot))) 2).step s =
      (s.advance 2).put 14#5 (sboxSlotBase s slot) := by
  by_cases h : slot = 0
  · subst slot
    change (s.advance 2).put 14#5 (s.reg 0#5 + s.reg 2#5) = _
    rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]
    simp [sboxSlotBase, sboxSlot]
  · rw [if_neg h]
    rfl

private theorem count_setup (s : CPU) :
    (scalar (.addi 13#5 0#5 56#64) 4).step s = (s.advance 4).put 13#5 56#64 := by
  change (s.advance 4).put 13#5 (s.reg 0#5 + 56#64) = _
  rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]

private def prepareIndex (s : CPU) (slot : Fin 4) : CPU :=
  (((s.advance 2).put 14#5 (sboxSlotBase s slot)).advance 4).put 13#5 56#64

private theorem prep_after_zero (s : CPU) (slot : Fin 4) :
    runDecoded (multiplyPrep slot) s =
      prepareIndex ((List.finRange 8).foldl (planeWrite resultReg (fun _ => 0)) s) slot := by
  unfold multiplyPrep
  rw [run_append, zeroed_planes]
  simp only [runDecoded, List.foldl_cons, List.foldl_nil, coefficient_setup, count_setup]
  rfl

private theorem prepare_index_frame (s : CPU) (slot : Fin 4) :
    let out := prepareIndex s slot
    out.reg 13#5 = 56#64 ∧ out.reg 14#5 = sboxSlotBase s slot ∧ out.mem = s.mem ∧ out.pc = s.pc + 6#64 ∧
      ∀ r : Reg, r ≠ 13#5 → r ≠ 14#5 → out.reg r = s.reg r := by
  simp (config := {decide := true}) only [prepareIndex, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    if_true, if_false, BitVec.add_assoc, BitVec.reduceAdd, true_and]
  intro r notCounter notBase
  by_cases zero : r = 0#5
  · subst r
    rfl
  · simp [zero, show r ≠ 13#5 from notCounter, show r ≠ 14#5 from notBase]

set_option maxHeartbeats 500000 in
theorem multiply_prep_effect (s : CPU) (slot : Fin 4) :
    let out := runDecoded (multiplyPrep slot) s
    squareInputs out = squareInputs s ∧ squareOutputs out = (fun _ => 0) ∧
      out.reg 13#5 = 56#64 ∧ out.reg 14#5 = sboxSlotBase s slot ∧
      out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.pc = s.pc + 22#64 := by
  let zeroed := (List.finRange 8).foldl (planeWrite resultReg (fun _ => 0)) s
  obtain ⟨mem, pc, kept⟩ := plane_write_frame resultReg (fun _ => 0) s (List.finRange 8)
  obtain ⟨count, coeff, tailMem, tailPC, tailRegs⟩ := prepare_index_frame zeroed slot
  have apart : ∀ i j : Fin 8, inputReg i ≠ resultReg j := by decide +kernel
  have resultFrame : ∀ i : Fin 8, resultReg i ≠ 13#5 ∧ resultReg i ≠ 14#5 := by decide +kernel
  have inputFrame : ∀ i : Fin 8, inputReg i ≠ 13#5 ∧ inputReg i ≠ 14#5 := by decide +kernel
  have injective : ∀ i j : Fin 8, resultReg i = resultReg j → i = j := by decide +kernel
  have values := plane_write_values resultReg (by decide +kernel) (fun _ _ h => injective _ _ h)
    (fun _ => 0) s (List.finRange 8)
  have sp : zeroed.reg 2#5 = s.reg 2#5 := kept 2 (by decide +kernel)
  have nextPtr : zeroed.reg 10#5 = s.reg 10#5 := kept 10 (by decide +kernel)
  have sameBase : sboxSlotBase zeroed slot = sboxSlotBase s slot :=
    congrArg (· + BitVec.ofNat 64 (sboxSlot slot)) sp
  dsimp only
  rw [prep_after_zero]
  refine ⟨?_, ?_, count, coeff.trans sameBase, tailMem.trans mem,
    (tailRegs 2 (by decide) (by decide)).trans sp, (tailRegs 10 (by decide) (by decide)).trans nextPtr, ?_⟩
  · funext i
    exact (tailRegs (inputReg i) (inputFrame i).1 (inputFrame i).2).trans (kept _ (apart i))
  · funext i
    exact (tailRegs (resultReg i) (resultFrame i).1 (resultFrame i).2).trans ((values i).trans (if_pos (List.mem_finRange i)))
  · have zeroPC : zeroed.pc = s.pc + 16#64 := pc
    rw [tailPC, zeroPC, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.RISCV64
