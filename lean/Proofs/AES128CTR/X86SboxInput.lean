import Proofs.AES128CTR.X86SboxScratch

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.X86_64 (read64_write64 stack_read_other)

def sourcePlanes (s : Cpu) : Planes 64 :=
  fun i => s.mem.readSize .q (laneAddress (s.regs.get .rdi) i)

def inputScratchAddress (sp : Val) (slot : Fin 2) (i : Fin 8) : Val :=
  sp + BitVec.ofNat 64 (64 * slot.val + 8 * i.val)

private def inputMove (i : Fin 8) (slot : Fin 2) : Instr :=
  let offset := 64 * slot.val + 8 * i.val
  ⟨.mov .q (.mem (fromReg .rsp (BitVec.ofNat 64 offset))) (.reg .rax), if offset = 0 then 4 else 5⟩

private def inputLoad (i : Fin 8) : Instr := loadWord .rax .rdi (BitVec.ofNat 64 (8 * i.val)) (laneBytes i)

def initializeLaneCode (i : Fin 8) : List Instr := [inputLoad i, inputMove i 0, inputMove i 1]

def initializeCode : List Instr := (List.finRange 8).flatMap initializeLaneCode

set_option maxRecDepth 4096 in
theorem initialize_bound :
    ((sboxInstructions.drop 5).take 24).mapM decodeChunk = some initializeCode := by decide +kernel

def writeInputLane (m : Mem) (sp : Val) (i : Fin 8) (word : Val) : Mem :=
  (m.writeSize .q (inputScratchAddress sp 0 i) word).writeSize .q (inputScratchAddress sp 1 i) word

private theorem input_store (s : Cpu) (i : Fin 8) (slot : Fin 2) (live : s.ms = none) :
    step (inputMove i slot) s = {s with
      mem := s.mem.writeSize .q (inputScratchAddress (s.regs.get .rsp) slot i) (s.regs.get .rax)
      rip := s.rip + BitVec.ofNat 64 (if 64 * slot.val + 8 * i.val = 0 then 4 else 5)} := by
  rw [inputMove, step_mov_mem_reg .q _ _ live rfl]
  simp [inputScratchAddress, Cpu.getReg, fromReg, Ea.addr, Ea.offset]

def initializeLane (s : Cpu) (i : Fin 8) : Cpu := execute (initializeLaneCode i) s

private theorem initialize_lane_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    let out := initializeLane s i
    out.mem = writeInputLane s.mem (s.regs.get .rsp) i (sourcePlanes s i) ∧
      out.regs.get .rdi = s.regs.get .rdi ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
      out.rip = s.rip + (if i = 0 then 12#64 else 14#64) := by
  have load : step (inputLoad i) s = {s with
      regs := s.regs.set .rax (sourcePlanes s i)
      rip := s.rip + BitVec.ofNat 64 (laneBytes i)} := load_word_effect s .rax .rdi _ _ live
  simp only [initializeLane, initializeLaneCode, execute, List.foldl_cons, List.foldl_nil, load]
  rw [input_store _ i 0 (by exact live), input_store _ i 1 (by exact live)]
  have getStack := Regs.get_set_ne s.regs .rax .rsp (sourcePlanes s i) (by decide)
  have getSource := Regs.get_set_ne s.regs .rax .rdi (sourcePlanes s i) (by decide)
  have getWord := Regs.get_set_same s.regs .rax (sourcePlanes s i)
  simp only [getStack, getSource, getWord, writeInputLane, live]
  fin_cases i <;> simp [laneBytes, BitVec.add_assoc]

structure SboxInputSeparation (s : Cpu) : Prop where
  sourceOutsideScratch : ∀ (i b : Fin 8), 320 ≤
    ((laneAddress (s.regs.get .rdi) i + BitVec.ofNat 64 b.val) - s.regs.get .rsp).toNat

theorem initialized_lane_outside (m : Mem) (sp : Val) (i : Fin 8) (word p : Val)
    (apart : 128 ≤ (p - sp).toNat) :
    (writeInputLane m sp i word).read p = m.read p := by
  have room (slot : Fin 2) : 8 ≤ (p - inputScratchAddress sp slot i).toNat :=
    region_store_delta _ _ _ _ _ (by have := slot.isLt; have := i.isLt; omega) apart
  rw [writeInputLane, store64_outside _ _ _ _ (room 1), store64_outside _ _ _ _ (room 0)]

private theorem initialize_source_unchanged (s : Cpu) (i : Fin 8) (live : s.ms = none)
    (separate : SboxInputSeparation s) :
    sourcePlanes (initializeLane s i) = sourcePlanes s := by
  obtain ⟨mem, ptr, _, _, _⟩ := initialize_lane_effect s i live
  funext j
  unfold sourcePlanes
  rw [mem, ptr]
  apply Mem.readN_congr _ _ _ 8
  intro b fits
  exact initialized_lane_outside _ _ _ _ _
    (Nat.le_trans (by decide : 128 ≤ 320) (separate.sourceOutsideScratch j ⟨b, fits⟩))

private theorem initialized_read (m : Mem) (sp : Val) (i j : Fin 8) (slot : Fin 2) (word : Val) :
    (writeInputLane m sp i word).readSize .q (inputScratchAddress sp slot j) =
      if i = j then word else m.readSize .q (inputScratchAddress sp slot j) := by
  have stable (m : Mem) (written : Fin 2) (apart : written ≠ slot ∨ i ≠ j) :
      (m.writeSize .q (inputScratchAddress sp written i) word).readSize .q (inputScratchAddress sp slot j) =
        m.readSize .q (inputScratchAddress sp slot j) := by
    unfold inputScratchAddress
    apply stack_read_other
    intro b
    have bound (s t : Fin 2) (i j : Fin 8) (b : Fin 8)
        (distinct : s.val ≠ t.val ∨ i.val ≠ j.val) :
        8 ≤ (BitVec.ofNat 64 (64 * t.val + 8 * j.val) + BitVec.ofNat 64 b.val -
          BitVec.ofNat 64 (64 * s.val + 8 * i.val)).toNat := by
      have hs := s.isLt
      have ht := t.isLt
      have hi := i.isLt
      have hj := j.isLt
      have hb := b.isLt
      simp only [← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    apply bound
    exact apart.elim (fun ne => Or.inl (fun e => ne (Fin.ext e))) (fun ne => Or.inr (fun e => ne (Fin.ext e)))
  unfold writeInputLane
  by_cases same : i = j
  · subst j
    rw [if_pos rfl]
    fin_cases slot
    · change _ = word
      rw [stable _ 1 (Or.inl (by decide))]
      exact read64_write64 _ _ _
    · exact read64_write64 _ _ _
  · rw [if_neg same, stable _ 1 (Or.inr same), stable m 0 (Or.inr same)]

def SboxInputState (start out : Cpu) (indices : List (Fin 8)) : Prop :=
  (∀ (slot : Fin 2) (i : Fin 8),
    out.mem.readSize .q (inputScratchAddress (out.regs.get .rsp) slot i) =
      if i ∈ indices then sourcePlanes start i
      else start.mem.readSize .q (inputScratchAddress (start.regs.get .rsp) slot i)) ∧
    sourcePlanes out = sourcePlanes start ∧ out.regs.get .rsp = start.regs.get .rsp ∧
    out.regs.get .rdi = start.regs.get .rdi ∧ out.ms = none

theorem initialize_fold_effect (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none)
    (separate : SboxInputSeparation s) :
    SboxInputState s (indices.foldl initializeLane s) indices := by
  induction indices generalizing s with
  | nil => exact ⟨fun _ _ => rfl, rfl, rfl, rfl, live⟩
  | cons i tail ih =>
    let next := initializeLane s i
    obtain ⟨mem, ptr, stack, ready, _⟩ := initialize_lane_effect s i live
    have inputs := initialize_source_unchanged s i live separate
    have apart : SboxInputSeparation next := by
      constructor
      intro i j
      rw [ptr, stack]
      exact separate.sourceOutsideScratch i j
    obtain ⟨data, source, outStack, outPtr, running⟩ := ih next ready apart
    refine ⟨?_, source.trans inputs, outStack.trans stack, outPtr.trans ptr, running⟩
    intro slot j
    change (tail.foldl initializeLane next).mem.readSize .q
      (inputScratchAddress ((tail.foldl initializeLane next).regs.get .rsp) slot j) = _
    rw [data, inputs, stack, mem, initialized_read]
    by_cases same : i = j
    · subst j
      simp only [List.mem_cons, true_or, if_true]
      split <;> rfl
    · simp only [List.mem_cons, Ne.symm same, false_or, if_neg same]

def initializeSbox (s : Cpu) : Cpu := (List.finRange 8).foldl initializeLane s

private def initializeSpan (i : Fin 8) : Nat := if i = 0 then 12 else 14

private theorem initialize_fold_cursor (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) :
    (indices.foldl initializeLane s).rip = s.rip + BitVec.ofNat 64 ((indices.map initializeSpan).sum) := by
  induction indices generalizing s with
  | nil => exact (BitVec.add_zero _).symm
  | cons i tail ih =>
    let next := initializeLane s i
    obtain ⟨_, _, _, running, cursor⟩ := initialize_lane_effect s i live
    have atNext : next.rip = s.rip + BitVec.ofNat 64 (initializeSpan i) := by
      rw [cursor]
      by_cases first : i = 0 <;> simp [initializeSpan, first]
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih next running, atNext, BitVec.add_assoc, BitVec.ofNat_add]

theorem initialize_cursor (s : Cpu) (live : s.ms = none) : (initializeSbox s).rip = s.rip + 110#64 :=
  initialize_fold_cursor s (List.finRange 8) live

theorem initialize_outside (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 128 ≤ (p - s.regs.get .rsp).toNat) : (initializeSbox s).mem.read p = s.mem.read p := by
  have fold (indices : List (Fin 8)) (s : Cpu) (live : s.ms = none)
      (outside : 128 ≤ (p - s.regs.get .rsp).toNat) :
      (indices.foldl initializeLane s).mem.read p = s.mem.read p := by
    induction indices generalizing s with
    | nil => rfl
    | cons i tail ih =>
      let next := initializeLane s i
      obtain ⟨memory, _, stack, active, _⟩ := initialize_lane_effect s i live
      have apart : 128 ≤ (p - next.regs.get .rsp).toNat := by rwa [stack]
      change (tail.foldl initializeLane next).mem.read p = _
      rw [ih next active apart, memory]
      exact initialized_lane_outside _ _ _ _ _ outside
  exact fold _ s live outside

theorem initialize_effect (s : Cpu) (live : s.ms = none) (separate : SboxInputSeparation s) :
    let out := initializeSbox s
    scratchPlanes out 0 = sourcePlanes s ∧ scratchPlanes out 64 = sourcePlanes s ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none := by
  obtain ⟨data, _, stack, ptr, running⟩ := initialize_fold_effect s (List.finRange 8) live separate
  refine ⟨?_, ?_, stack, ptr, running⟩
  · funext i
    have value := (data 0 i).trans (if_pos (List.mem_finRange i))
    simpa only [scratchPlanes, inputScratchAddress, laneAddress, BitVec.ofNat_add, BitVec.add_assoc] using value
  · funext i
    have value := (data 1 i).trans (if_pos (List.mem_finRange i))
    simpa only [scratchPlanes, inputScratchAddress, laneAddress, BitVec.ofNat_add, BitVec.add_assoc] using value

end Crypto.AES128CTR.X86_64
