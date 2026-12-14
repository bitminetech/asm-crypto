import Proofs.AES128CTR.X86TransposeSequence
import Proofs.X86_64.Memory64

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def laneAddress (base : Val) (i : Fin 8) : Val := base + BitVec.ofNat 64 (8 * i.val)
def laneBytes (i : Fin 8) : Nat := if i.val = 0 then 3 else 4

def loadLane (i : Fin 8) : Instr := loadWord (transposeRegister i) .rdi (BitVec.ofNat 64 (8 * i.val)) (laneBytes i)
def storeLane (i : Fin 8) : Instr :=
  ⟨.mov .q (.mem (fromReg .rdi (BitVec.ofNat 64 (8 * i.val)))) (.reg (transposeRegister i)), laneBytes i⟩

def loadLanes : List Instr := (List.finRange 8).map loadLane
def storeLanes : List Instr := (List.finRange 8).map storeLane

def loadDirection : Instr := loadWord .rsi .rsi 0#64 3
def loadBitsliceArguments : List Instr := loadLanes ++ [loadDirection]
def clearBitsliceStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def storeBitsliceResult : List Instr := storeLanes ++ [clearBitsliceStatus]

def testDirection (inverse : Bool) : List Instr :=
  [⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩, ⟨.jcc (if inverse then .ne else .e) 0x144#64, 6⟩]

theorem bitslice_io_bound :
    ((bitsliceInstructions.drop 4).take 8).mapM decodeChunk = some loadLanes ∧
    ((bitsliceInstructions.drop 353).take 8).mapM decodeChunk = some storeLanes ∧
    ((bitsliceInstructions.drop 13).take 2).mapM decodeChunk = some (testDirection false) ∧
    ((bitsliceInstructions.drop 267).take 2).mapM decodeChunk = some (testDirection true) := by
  decide +kernel

theorem load_lane_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    step (loadLane i) s = {s with
      regs := s.regs.set (transposeRegister i) (s.mem.readSize .q (laneAddress (s.regs.get .rdi) i))
      rip := s.rip + BitVec.ofNat 64 (laneBytes i)} :=
  load_word_effect s _ .rdi _ (laneBytes i) live

theorem store_lane_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    step (storeLane i) s = {s with
      mem := s.mem.writeSize .q (laneAddress (s.regs.get .rdi) i) (s.regs.get (transposeRegister i))
      rip := s.rip + BitVec.ofNat 64 (laneBytes i)} := by
  rw [storeLane, step_mov_mem_reg .q _ _ live rfl]
  simp [laneAddress, Cpu.getReg, fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem direction_test_effect (s : Cpu) (inverse : Bool) (live : s.ms = none)
    (destination : canonical (s.rip + 0x14d#64) = true) :
    let out := execute (testDirection inverse) s
    out.rip = s.rip + (if (s.regs.get .rsi = 0#64) = (inverse = false) then 0x14d#64 else 9#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [testDirection, execute, List.foldl_cons, List.foldl_nil]
  rw [step_test_reg_reg .q .rsi .rsi live]
  rw [step_jcc]
  · cases inverse <;> by_cases zero : s.regs.get .rsi = 0#64 <;>
      simp [zero, Cpu.getReg, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, BitVec.add_assoc, live]
  · exact live
  · intro _
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using destination

private theorem execute_append (a b : List Instr) (s : Cpu) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

private theorem load_lane_list (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) (unique : indices.Nodup) :
    let out := execute (indices.map loadLane) s
    (∀ i : Fin 8, transposeWords out i = if i ∈ indices then s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)
      else transposeWords s i) ∧
    (∀ r, (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + BitVec.ofNat 64 ((indices.map laneBytes).sum) ∧ out.ms = none := by
  induction indices generalizing s with
  | nil => simp [execute, live]
  | cons first rest ih =>
    let next := step (loadLane first) s
    have frame : next = {s with
        regs := s.regs.set (transposeRegister first) (s.mem.readSize .q (laneAddress (s.regs.get .rdi) first))
        rip := s.rip + BitVec.ofNat 64 (laneBytes first)} := load_lane_effect s first live
    have restUnique := List.nodup_cons.mp unique
    have source : ∀ i : Fin 8, GPR.rdi ≠ transposeRegister i := by decide +kernel
    have preserved (r : GPR) (outside : r ≠ transposeRegister first) : next.regs.get r = s.regs.get r := by
      rw [frame]
      exact Regs.get_set_ne _ _ _ _ outside.symm
    have still : next.ms = none := by rw [frame]; exact live
    obtain ⟨words, regs, mem, pc, status⟩ := ih next still restUnique.2
    have control : next.rip = s.rip + BitVec.ofNat 64 (laneBytes first) := by rw [frame]
    have contents : next.mem = s.mem := by rw [frame]
    simp only [List.map_cons, show loadLane first :: List.map loadLane rest = [loadLane first] ++ rest.map loadLane from rfl,
      execute_append]
    refine ⟨?_, fun r outside => (regs r outside).trans (preserved r (outside first)), mem.trans contents, ?_, status⟩
    · intro i
      change transposeWords (execute (rest.map loadLane) next) i = _
      rw [words, contents, preserved .rdi (source first)]
      by_cases firstLane : i = first
      · subst i
        rw [if_neg restUnique.1, if_pos List.mem_cons_self]
        simp only [transposeWords, frame, Regs.get_set_same]
      · have injective : ∀ a b : Fin 8, transposeRegister a = transposeRegister b → a = b := by decide +kernel
        have same : transposeWords next i = transposeWords s i := preserved _ (fun eq => firstLane (injective _ _ eq))
        simp only [same, List.mem_cons, firstLane, false_or]
    · change (execute (rest.map loadLane) next).rip = _
      rw [pc, control, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

theorem load_lanes_effect (s : Cpu) (live : s.ms = none) :
    let out := execute loadLanes s
    transposeWords out = (fun i => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)) ∧
    (∀ r, (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + 31#64 ∧ out.ms = none := by
  obtain ⟨words, regs, mem, pc, status⟩ := load_lane_list s (List.finRange 8) live (by decide +kernel)
  refine ⟨?_, regs, mem, pc, status⟩
  funext i
  have member : i ∈ List.finRange 8 := by fin_cases i <;> decide +kernel
  simpa only [loadLanes, if_pos member] using words i

theorem load_bitslice_arguments_effect (s : Cpu) (live : s.ms = none) :
    let out := execute loadBitsliceArguments s
    transposeWords out = (fun i => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)) ∧
    (∀ r, r ≠ .rsi → (∀ i : Fin 8, r ≠ transposeRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + 34#64 ∧ out.ms = none ∧
    out.regs.get .rsi = s.mem.readSize .q (s.regs.get .rsi) := by
  let lanes := execute loadLanes s
  obtain ⟨words, regs, mem, pc, active⟩ := load_lanes_effect s live
  have read := load_word_effect lanes .rsi .rsi 0#64 3 active
  have mode := regs .rsi (by decide +kernel)
  have tail : execute loadBitsliceArguments s = step loadDirection lanes := by
    rw [loadBitsliceArguments, execute_append]
    rfl
  rw [tail, loadDirection, read]
  simp only [BitVec.add_zero]
  refine ⟨?_, ?_, mem, ?_, active, ?_⟩
  · funext i
    unfold transposeWords
    rw [Regs.get_set_ne _ _ _ _ ((by decide +kernel : ∀ j : Fin 8, GPR.rsi ≠ transposeRegister j) i)]
    exact congrFun words i
  · intro r different safe
    rw [Regs.get_set_ne _ _ _ _ different.symm]
    exact regs r safe
  · rw [pc, BitVec.add_assoc]
    rfl
  · rw [Regs.get_set_same, mem, mode]

def writeLanes (m : Mem) (base : Val) (words : Words) (indices : List (Fin 8)) : Mem :=
  indices.foldl (fun mem i => mem.writeSize .q (laneAddress base i) (words i)) m

private theorem store_lane_list (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) :
    let out := execute (indices.map storeLane) s
    out.mem = writeLanes s.mem (s.regs.get .rdi) (transposeWords s) indices ∧ out.regs = s.regs ∧
      out.rip = s.rip + BitVec.ofNat 64 ((indices.map laneBytes).sum) ∧ out.ms = none := by
  induction indices generalizing s with
  | nil => simp [execute, writeLanes, live]
  | cons first rest ih =>
    let next := step (storeLane first) s
    have frame := store_lane_effect s first live
    have pc : next.rip = s.rip + BitVec.ofNat 64 (laneBytes first) := by unfold next; rw [frame]
    have regs : next.regs = s.regs := by unfold next; rw [frame]
    have same : transposeWords next = transposeWords s := by
      funext i
      unfold transposeWords
      rw [regs]
    have memory : next.mem = s.mem.writeSize .q (laneAddress (s.regs.get .rdi) first) (transposeWords s first) := by
      unfold next
      rw [frame]
      rfl
    have running : next.ms = none := by unfold next; rw [frame]; exact live
    obtain ⟨mem, preserved, nextPC, status⟩ := ih next running
    simp only [List.map_cons, show storeLane first :: List.map storeLane rest = [storeLane first] ++ rest.map storeLane from rfl,
      execute_append]
    refine ⟨?_, preserved.trans regs, ?_, status⟩
    · change (execute (rest.map storeLane) next).mem = _
      rw [mem, memory, regs, same]
      rfl
    · change (execute (rest.map storeLane) next).rip = _
      rw [nextPC, pc, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

theorem store_lanes_effect (s : Cpu) (live : s.ms = none) :
    let out := execute storeLanes s
    out.mem = writeLanes s.mem (s.regs.get .rdi) (transposeWords s) (List.finRange 8) ∧ out.regs = s.regs ∧
      out.rip = s.rip + 31#64 ∧ out.ms = none :=
  store_lane_list s (List.finRange 8) live

theorem store_bitslice_result_effect (s : Cpu) (live : s.ms = none) :
    let out := execute storeBitsliceResult s
    out.mem = writeLanes s.mem (s.regs.get .rdi) (transposeWords s) (List.finRange 8) ∧
    (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) ∧
    out.rip = s.rip + 33#64 ∧ out.ms = none ∧ out.regs.get .rax = 0#64 := by
  let lanes := execute storeLanes s
  obtain ⟨mem, regs, pc, active⟩ := store_lanes_effect s live
  have tail : execute storeBitsliceResult s = step clearBitsliceStatus lanes := by
    rw [storeBitsliceResult, execute_append]
    rfl
  rw [tail, clearBitsliceStatus, step_xor_reg_reg .d .rax .rax active]
  refine ⟨mem, ?_, ?_, active, ?_⟩
  · intro r different
    rw [Regs.get_set_ne _ _ _ _ different.symm, regs]
  · rw [pc, BitVec.add_assoc]
    rfl
  · simp [Regs.get_set_same, Cpu.getReg, Value.trunc, Value.writeView, Size.mask]

end Crypto.AES128CTR.X86_64
