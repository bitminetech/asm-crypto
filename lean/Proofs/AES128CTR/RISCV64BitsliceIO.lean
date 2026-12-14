import Proofs.AES128CTR.RISCV64TransposeSequence

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private def maskGroupBytes (i : Fin 6) : Nat := (#v[20, 14, 10, 4, 10, 20])[i]
private def maskGroupRegister (i : Fin 6) : Reg := (#v[12#5, 13#5, 8#5, 14#5, 15#5, 16#5])[i]
private def maskGroupValue (i : Fin 6) : BitVec 64 :=
  (#v[0x00AA00AA00AA00AA#64, 0x0000CCCC0000CCCC#64, 0x00000000F0F0F0F0#64,
    0x00000000FFFFFFFF#64, 0x0000FFFF0000FFFF#64, 0x00FF00FF00FF00FF#64])[i]

private def lui (r : Reg) (value : BitVec 64) : Op := .core (.core (.core (.lui r value)))
private def add (r : Reg) (value : BitVec 64) (width : Nat) : Op := scalar (.addi r r value) width
private def shl (r : Reg) (amount : BitVec 6) : Op := scalar (.slli r r amount) 2
private def shr (r : Reg) (amount : BitVec 6) : Op := scalar (.srli r r amount) 2

private def maskGroupCode (i : Fin 6) : List Op :=
  (#v[[lui 12 0x550000, add 12 0x55 4, shl 12 16, add 12 0x55 4, shl 12 17, add 12 0xaa 4],
    [lui 13 0x3333000, shl 13 10, add 13 13 2, shl 13 12, add 13 (-0x334#64) 4],
    [lui 8 0xf0f1000, add 8 (-0xf1#64) 4, shl 8 4],
    [scalar (.addi 14 0 (-1#64)) 2, shr 14 32],
    [lui 15 0xfffffffff0001000#64, shl 15 20, add 15 (-1#64) 2, shr 15 16],
    [lui 16 0xff0000, add 16 0xff 4, shl 16 16, add 16 0xff 4, shl 16 16, add 16 0xff 4]])[i]

def maskSetupCode : List Op := (List.finRange 6).flatMap maskGroupCode

def laneAddress (s : CPU) (i : Fin 8) : BitVec 64 := s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)

def loadLaneCode (i : Fin 8) : Op := scalar (.load .double (transposeRegister i) 10 (BitVec.ofNat 64 (8 * i.val))) 4
def storeLaneCode (i : Fin 8) : Op := scalar (.store .double (transposeRegister i) 10 (BitVec.ofNat 64 (8 * i.val))) 4

def loadLanes : List Op := (List.finRange 8).map loadLaneCode
def storeLanes : List Op := (List.finRange 8).map storeLaneCode

def loadDirection : Op := scalar (.load .double 11 11 0#64) 2
def loadBitsliceArguments : List Op := loadLanes ++ [loadDirection]
def clearBitsliceStatus : Op := scalar (.addi 10 0 0#64) 2
def storeBitsliceResult : List Op := storeLanes ++ [clearBitsliceStatus]

def beforeBitslice : Op := scalar (.branch .eq 11 0 250) 2
def afterBitslice : Op := scalar (.branch .ne 11 0 250) 2

theorem mask_io_branch_bound :
    ((bitsliceInstructions.drop 3).take 26).mapM decodeChunk = some maskSetupCode ∧
    ((bitsliceInstructions.drop 29).take 8).mapM decodeChunk = some loadLanes ∧
    ((bitsliceInstructions.drop 328).take 8).mapM decodeChunk = some storeLanes ∧
    bitsliceInstructions[38]?.bind decodeChunk = some beforeBitslice ∧
    bitsliceInstructions[255]?.bind decodeChunk = some afterBitslice := by
  decide +kernel

private theorem same_put (s : CPU) (r : Reg) (first last : BitVec 64) : (s.put r first).put r last = s.put r last := by
  simp [Crypto.RISCV64.CPU.put, Vector.set_set]

private theorem advance_put (s : CPU) (r : Reg) (value : BitVec 64) (n : Nat) :
    (s.put r value).advance n = (s.advance n).put r value := rfl

private theorem advance_twice (s : CPU) (n m : Nat) : (s.advance n).advance m = s.advance (n + m) := by
  simp [Crypto.RISCV64.CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 4096 in
private theorem mask_group_effect (s : CPU) (i : Fin 6) :
    runDecoded (maskGroupCode i) s = (s.advance (maskGroupBytes i)).put (maskGroupRegister i) (maskGroupValue i) := by
  fin_cases i <;>
    simp (config := {decide := true}) [maskGroupCode, maskGroupBytes, maskGroupRegister, maskGroupValue,
      lui, add, shl, shr, scalar, Crypto.Poly1305.RISCV64.scalar,
      runDecoded, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, same_put, advance_put, advance_twice,
      show s.reg 0#5 = 0#64 from rfl]

private def putMaskGroup (s : CPU) (i : Fin 6) : CPU := (s.advance (maskGroupBytes i)).put (maskGroupRegister i) (maskGroupValue i)

private theorem mask_groups_effect (s : CPU) (groups : List (Fin 6)) :
    runDecoded (groups.flatMap maskGroupCode) s = groups.foldl putMaskGroup s := by
  induction groups generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.flatMap_cons, run_append, mask_group_effect, List.foldl_cons, putMaskGroup, ih]

theorem mask_setup_values (s : CPU) : TransposeMasks (runDecoded maskSetupCode s) := by
  rw [maskSetupCode, mask_groups_effect]
  have groups : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide +kernel
  rw [groups]
  constructor
  · simp (config := {decide := true}) [putMaskGroup, maskGroupRegister, maskGroupValue]
  · simp (config := {decide := true}) [putMaskGroup, maskGroupRegister, maskGroupValue]
  · simp (config := {decide := true}) [putMaskGroup, maskGroupRegister, maskGroupValue]
  · intro i
    fin_cases i <;> simp (config := {decide := true}) [putMaskGroup, maskGroupRegister, maskGroupValue, byteMaskRegister, byteSwapAt, byteSwaps]

theorem mask_setup_frame (s : CPU) :
    let out := runDecoded maskSetupCode s
    out.mem = s.mem ∧ out.pc = s.pc + 78#64 ∧ out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 11#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 1#5 = s.reg 1#5 := by
  dsimp only
  rw [maskSetupCode, mask_groups_effect]
  have groups : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide +kernel
  rw [groups]
  simp (config := {decide := true}) [putMaskGroup, maskGroupBytes, maskGroupRegister, advance_put, advance_twice]

theorem before_bitslice_effect (s : CPU) :
    beforeBitslice.step s = s.advance (if s.reg 11#5 = 0#64 then 250 else 2) := by
  by_cases forward : s.reg 11#5 = 0#64 <;>
    simp [beforeBitslice, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, forward, show s.reg 0#5 = 0#64 from rfl]

theorem after_bitslice_effect (s : CPU) :
    afterBitslice.step s = s.advance (if s.reg 11#5 = 0#64 then 2 else 250) := by
  by_cases forward : s.reg 11#5 = 0#64 <;>
    simp [afterBitslice, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, forward, show s.reg 0#5 = 0#64 from rfl]

theorem load_lane_effect (s : CPU) (i : Fin 8) :
    (loadLaneCode i).step s = (s.advance 4).put (transposeRegister i) (s.mem.read64 (laneAddress s i)) := by
  rfl

theorem store_lane_effect (s : CPU) (i : Fin 8) :
    (storeLaneCode i).step s = { (s.advance 4) with
      mem := s.mem.write64 (laneAddress s i) (s.reg (transposeRegister i)) } := by
  rfl

private theorem load_lane_sequence (s : CPU) (indices : List (Fin 8)) (distinct : indices.Nodup) :
    let out := runDecoded (indices.map loadLaneCode) s
    (∀ i : Fin 8, transposeWords out i = if i ∈ indices then s.mem.read64 (laneAddress s i) else transposeWords s i) ∧
    (∀ r, (∀ i : Fin 8, r ≠ transposeRegister i) → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (4 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [runDecoded]
  | cons first tail ih =>
    let next := (loadLaneCode first).step s
    have noDup := List.nodup_cons.mp distinct
    have memory : next.mem = s.mem := by unfold next; rw [load_lane_effect]; rfl
    have moved : next.pc = s.pc + 4#64 := by unfold next; rw [load_lane_effect]; rfl
    have reg (r : Reg) (different : r ≠ transposeRegister first) : next.reg r = s.reg r := by
      unfold next
      rw [load_lane_effect]
      by_cases zero : r = 0#5
      · subst r
        rfl
      · simp [zero, different]
    have a0 : ∀ i : Fin 8, (10#5 : Reg) ≠ transposeRegister i := by decide +kernel
    have addr (i : Fin 8) : laneAddress next i = laneAddress s i := by
      unfold laneAddress
      rw [reg (10#5) (a0 first)]
    obtain ⟨words, frame, mem, pc⟩ := ih next noDup.2
    have append : (first :: tail).map loadLaneCode = [loadLaneCode first] ++ tail.map loadLaneCode := rfl
    dsimp only
    rw [append, run_append]
    refine ⟨?_, fun r outside => (frame r outside).trans (reg r (outside first)), mem.trans memory, ?_⟩
    · intro i
      change transposeWords (runDecoded (tail.map loadLaneCode) next) i = _
      rw [words, memory, addr]
      by_cases current : i = first
      · subst i
        rw [if_neg noDup.1, if_pos List.mem_cons_self]
        have nonzero : ∀ j : Fin 8, transposeRegister j ≠ 0#5 := by decide +kernel
        unfold transposeWords next
        rw [load_lane_effect]
        rw [Crypto.RISCV64.reg_put, if_neg (show transposeRegister first ≠ (0 : Reg) from nonzero first), if_pos rfl]
      · have inj : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
        have same : transposeWords next i = transposeWords s i := reg _ (fun eq => current (inj _ _ eq))
        simp only [List.mem_cons, current, false_or, same]
    · change (runDecoded (tail.map loadLaneCode) next).pc = _
      rw [pc, moved, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 4#64]

theorem load_lanes_effect (s : CPU) :
    let out := runDecoded loadLanes s
    transposeWords out = (fun i => s.mem.read64 (laneAddress s i)) ∧
      (∀ r, (∀ i : Fin 8, r ≠ transposeRegister i) → out.reg r = s.reg r) ∧
      out.mem = s.mem ∧ out.pc = s.pc + 32#64 := by
  obtain ⟨words, regs, mem, pc⟩ := load_lane_sequence s (List.finRange 8) (by decide +kernel)
  refine ⟨?_, regs, mem, pc⟩
  funext i
  have inside : i ∈ List.finRange 8 := by fin_cases i <;> decide +kernel
  simpa only [loadLanes, if_pos inside] using words i

theorem load_direction_effect (s : CPU) :
    loadDirection.step s = (s.advance 2).put 11 (s.mem.read64 (s.reg 11)) := by
  change (s.advance 2).put 11 (s.mem.read64 (s.reg 11 + 0#64)) = _
  rw [BitVec.add_zero]

private theorem loaded_direction_frame (s : CPU) :
    let out := loadDirection.step s
    transposeWords out = transposeWords s ∧
    (∀ r, r ≠ 11#5 → out.reg r = s.reg r) ∧ out.mem = s.mem ∧ out.pc = s.pc + 2#64 ∧
      out.reg 11#5 = s.mem.read64 (s.reg 11#5) := by
  rw [load_direction_effect]
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · funext i
    unfold transposeWords
    have nonzero : ∀ j : Fin 8, transposeRegister j ≠ (0 : Reg) := by decide +kernel
    have other : ∀ j : Fin 8, transposeRegister j ≠ (11 : Reg) := by decide +kernel
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, nonzero i, other i, if_false]
  · intro r mode
    by_cases zero : r = (0 : Reg)
    · subst r; rfl
    · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, zero,
        (show r ≠ (11 : Reg) from mode), if_false]
  · rw [Crypto.RISCV64.reg_put]; rfl

theorem load_bitslice_arguments_effect (s : CPU) :
    let out := runDecoded loadBitsliceArguments s
    transposeWords out = (fun i => s.mem.read64 (laneAddress s i)) ∧
    (∀ r, r ≠ 11#5 → (∀ i : Fin 8, r ≠ transposeRegister i) → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 34#64 ∧ out.reg 11#5 = s.mem.read64 (s.reg 11#5) := by
  dsimp only
  have shape : runDecoded loadBitsliceArguments s = loadDirection.step (runDecoded loadLanes s) := by
    rw [loadBitsliceArguments, run_append]
    rfl
  rw [shape]
  have prior := load_lanes_effect s
  generalize runDecoded loadLanes s = lanes at prior ⊢
  obtain ⟨words, regs, mem, pc⟩ := prior
  obtain ⟨value, kept, memory, cursor, direction⟩ := loaded_direction_frame lanes
  refine ⟨value.trans words, fun r mode safe => (kept r mode).trans (regs r safe), memory.trans mem, ?_, ?_⟩
  · rw [cursor, pc, BitVec.add_assoc]
    rfl
  · rw [direction, mem, regs 11#5 (by decide +kernel)]

theorem load_bitslice_masks (s : CPU) (masks : TransposeMasks s) :
    TransposeMasks (runDecoded loadBitsliceArguments s) := by
  have kept := (load_bitslice_arguments_effect s).2.1
  refine ⟨(kept 12#5 (by decide) (by decide +kernel)).trans masks.bits7,
    (kept 13#5 (by decide) (by decide +kernel)).trans masks.bits14,
    (kept 8#5 (by decide) (by decide +kernel)).trans masks.bits28, ?_⟩
  intro i
  have outside : ∀ j : Fin 12, byteMaskRegister j ≠ 11#5 ∧
      ∀ k : Fin 8, byteMaskRegister j ≠ transposeRegister k := by decide +kernel
  exact (kept _ (outside i).1 (outside i).2).trans (masks.bytes i)

def writeLanes (m : Crypto.RISCV64.Memory) (base : BitVec 64) (words : Words) (indices : List (Fin 8)) :=
  indices.foldl (fun mem i => mem.write64 (base + BitVec.ofNat 64 (8 * i.val)) (words i)) m

private theorem store_lane_sequence (s : CPU) (indices : List (Fin 8)) :
    let out := runDecoded (indices.map storeLaneCode) s
    out.mem = writeLanes s.mem (s.reg 10#5) (transposeWords s) indices ∧
      out.regs = s.regs ∧ out.pc = s.pc + BitVec.ofNat 64 (4 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [runDecoded, writeLanes]
  | cons first tail ih =>
    let next := (storeLaneCode first).step s
    have nextPC : next.pc = s.pc + 4#64 := rfl
    have nextFrame : next.regs = s.regs := rfl
    have nextReg (r : Reg) : next.reg r = s.reg r := rfl
    have input : transposeWords next = transposeWords s := rfl
    have contents : next.mem = s.mem.write64 (laneAddress s first) (transposeWords s first) := rfl
    obtain ⟨mem, regs, pc⟩ := ih next
    have append : (first :: tail).map storeLaneCode = [storeLaneCode first] ++ tail.map storeLaneCode := rfl
    dsimp only
    rw [append, run_append]
    refine ⟨?_, regs.trans nextFrame, ?_⟩
    · change (runDecoded (tail.map storeLaneCode) next).mem = _
      rw [mem, contents, nextReg, input]
      rfl
    · change (runDecoded (tail.map storeLaneCode) next).pc = _
      rw [pc, nextPC, List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 4#64]

theorem store_lanes_effect (s : CPU) :
    let out := runDecoded storeLanes s
    out.mem = writeLanes s.mem (s.reg 10#5) (transposeWords s) (List.finRange 8) ∧
      out.regs = s.regs ∧ out.pc = s.pc + 32#64 :=
  store_lane_sequence s (List.finRange 8)

set_option maxHeartbeats 2500000 in
theorem store_bitslice_result_effect (s : CPU) :
    let out := runDecoded storeBitsliceResult s
    out.mem = writeLanes s.mem (s.reg 10#5) (transposeWords s) (List.finRange 8) ∧
    (∀ r, r ≠ 10#5 → out.reg r = s.reg r) ∧ out.pc = s.pc + 34#64 ∧ out.reg 10#5 = 0#64 := by
  let lanes := runDecoded storeLanes s
  obtain ⟨mem, regs, pc⟩ := store_lanes_effect s
  have shape : runDecoded storeBitsliceResult s = (lanes.advance 2).put 10 0#64 := by
    rw [storeBitsliceResult, run_append]
    rfl
  rw [shape]
  refine ⟨mem, ?_, ?_, ?_⟩
  · intro r apart
    by_cases zero : r = (0 : Reg)
    · subst r; rfl
    · have equal : lanes.reg r = s.reg r := by unfold CPU.reg; rw [show lanes.regs = s.regs from regs]
      simpa only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, zero,
        (show r ≠ (10 : Reg) from apart), if_false] using equal
  · change lanes.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [Crypto.RISCV64.reg_put]; rfl

end Crypto.AES128CTR.RISCV64
