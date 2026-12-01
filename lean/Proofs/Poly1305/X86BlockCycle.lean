import Proofs.Poly1305.X86BlockArithmetic
import Proofs.Poly1305.X86BlocksEnter

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def cycleSetup (n : Nat) : List Instr :=
  (zeroGuard ++ fullGuard) ++ (if n < 16 then prepareTailCode n else [])

def blockCycle (n : Nat) : List Instr := cycleSetup n ++ arithmeticPath ++ [repeatBlocks]

def blockAccumulator (s : Cpu) : Nat := accValue (s.regs.get .r8) (s.regs.get .r9) (s.regs.get .r10)

structure BlockRegisters (s : Cpu) (pad : Bool) : Prop where
  lowKey : (s.regs.get .r11).toNat < 2 ^ 60
  highKey : (s.regs.get .rbx).toNat < 2 ^ 60
  scaledKey : (s.regs.get .rbp).toNat = (s.regs.get .rbx).toNat + (s.regs.get .rbx).toNat / 4
  padBit : (byteView s.mem).read64 (s.regs.get .rsp + 16#64) = BitVec.ofNat 64 pad.toNat
  reduced : blockAccumulator s < 4 * radix ^ 2 + radix

structure CycleTargets (s : Cpu) : Prop where
  test : canonical s.rip = true
  done : canonical (s.rip + 196#64) = true
  full : canonical (s.rip + 57#64) = true
  copy : canonical (s.rip + 34#64) = true

def setupKept : List GPR := [.rsp, .rdi, .r8, .r9, .r10, .r11, .rbx, .rbp]

structure CycleInput (before ready : Cpu) : Prop where
  pc : ready.rip = before.rip + 57#64
  live : ready.ms = none
  count : ready.regs.get .rcx = if 16 ≤ remaining before then before.regs.get .rcx else 16#64
  source : ready.regs.get .rsi = if 16 ≤ remaining before then before.regs.get .rsi else before.regs.get .rsp
  regs : ∀ r ∈ setupKept, ready.regs.get r = before.regs.get r
  packed : packWords ((byteView ready.mem).read64 (ready.regs.get .rsi))
    ((byteView ready.mem).read64 (ready.regs.get .rsi + 8#64)) =
      littleEndian (messageAt (byteView before.mem) (before.regs.get .rsi) (min (remaining before) 16))
  frame : ∀ p, 16 ≤ (p - before.regs.get .rsp).toNat → ready.mem.read p = before.mem.read p

attribute [local irreducible] zeroGuard fullGuard prepareTailCode

set_option maxHeartbeats 6500000 in
theorem cycle_setup (s : Cpu) (live : s.ms = none) (targets : CycleTargets s)
    (nonzero : 0 < remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    CycleInput s (execute (cycleSetup (remaining s)) s) := by
  let front := execute zeroGuard s
  have notZero : s.regs.get .rcx ≠ 0#64 := by intro eq; simp [remaining, eq] at nonzero
  obtain ⟨zpc, zregs, zmem, zlive⟩ := zero_guard s live targets.done
  have frontPC : front.rip = s.rip + 9#64 := by rw [zpc, if_neg notZero]
  have fullPC : canonical (front.rip + 48#64) = true := by
    rw [frontPC, BitVec.add_assoc]
    exact targets.full
  let tested := execute fullGuard front
  obtain ⟨tpc, tregs, tmem, tlive⟩ := full_guard front zlive fullPC
  have regs : tested.regs = s.regs := tregs.trans zregs
  have mem : tested.mem = s.mem := tmem.trans zmem
  have length : remaining tested = remaining s := congrArg (fun r => (r.get .rcx).toNat) regs
  have firstLen : remaining front = remaining s := congrArg (fun r => (r.get .rcx).toNat) zregs
  by_cases full : 16 ≤ remaining s
  · have h : execute (cycleSetup (remaining s)) s = tested := by
      simp only [cycleSetup, if_neg (Nat.not_lt_of_ge full), List.append_nil, execute_append, front, tested]
    rw [h]
    refine ⟨?_, tlive, by simp only [regs, if_pos full], by simp only [regs, if_pos full],
      fun r _ => congrArg (·.get r) regs, ?_, fun p _ => congrArg (·.read p) mem⟩
    · rw [tpc, firstLen, if_pos full, frontPC, BitVec.add_assoc]
      rfl
    · rw [mem, regs, Nat.min_eq_right full, packed_full]
  · have short : remaining s < 16 := by omega
    have testPC : tested.rip = s.rip + 15#64 := by
      rw [tpc, firstLen, if_neg full, frontPC, BitVec.add_assoc]
      rfl
    have copyPC : canonical (tested.rip + 19#64) = true := by
      rw [testPC, BitVec.add_assoc]
      exact targets.copy
    let ready := execute (prepareTailCode (remaining tested)) tested
    have prep : TailData tested ready (remaining tested) := prepare_tail tested tlive copyPC
      (by rwa [length]) (by rwa [length])
      (fun i hi => by rw [regs]; exact apart i (by rwa [← length]))
    have actual : execute (cycleSetup (remaining s)) s = ready := by
      simp only [ready, length, cycleSetup, if_pos short, execute_append, tested, front]
    have packed := packed_tail (m := byteView tested.mem) (m' := byteView ready.mem)
      (by rw [length]; omega) prep.bytes
    rw [actual]
    refine ⟨?_, prep.live, by simp only [if_neg full, prep.count], by simp only [if_neg full, prep.source, regs],
      ?_, ?_, ?_⟩
    · rw [prep.pc, testPC, BitVec.add_assoc]
      rfl
    · intro r member
      have compatible : r ≠ .rdx ∧ r ≠ .rax ∧ r ≠ .rsi ∧ r ≠ .rcx := by
        simp only [setupKept, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨i, a, b, c⟩ := compatible
      exact (prep.regs r i a b c).trans (congrArg (·.get r) regs)
    · rw [prep.source, packed, mem, regs, length, Nat.min_eq_left short.le]
    · intro p away
      rw [prep.frame p (by rwa [regs]), mem]

structure CycleResult (before out : Cpu) (pad : Bool) : Prop where
  pc : out.rip = before.rip
  live : out.ms = none
  count : remaining out = remaining before - 16
  source : out.regs.get .rsi =
    (if 16 ≤ remaining before then before.regs.get .rsi else before.regs.get .rsp) + 16#64
  sp : out.regs.get .rsp = before.regs.get .rsp
  state : out.regs.get .rdi = before.regs.get .rdi
  lowKey : out.regs.get .r11 = before.regs.get .r11
  highKey : out.regs.get .rbx = before.regs.get .rbx
  acc : blockAccumulator out = foldedStep (before.regs.get .r11).toNat (before.regs.get .rbx).toNat
    (blockAccumulator before)
    (littleEndian (messageAt (byteView before.mem) (before.regs.get .rsi) (min (remaining before) 16))) pad
  frame : ∀ p, 16 ≤ (p - before.regs.get .rsp).toNat → out.mem.read p = before.mem.read p
  registers : BlockRegisters out pad

private def preservedWork : List GPR := [.rsp, .rdi, .rsi, .rcx, .r11, .rbx, .rbp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem arithmetic_effects (s : Cpu) (live : s.ms = none) :
    let out := execute arithmeticPath s
    out.rip = s.rip + 134#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      out.regs.get .rsi = s.regs.get .rsi + 16#64 ∧ out.regs.get .rcx = s.regs.get .rcx - 16#64 ∧
      ∀ r ∈ setupKept, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → out.regs.get r = s.regs.get r := by
  let added := execute blockAdd s
  let advanced := execute blockAdvance added
  let out := execute (blockMultiply ++ blockFold) advanced
  have addAllowed : blockAdd.all (workAllowed preservedWork) = true := by decide +kernel
  have restAllowed : (blockMultiply ++ blockFold).all (workAllowed preservedWork) = true := by decide +kernel
  obtain ⟨liveAdded, memAdded, pcAdded, regsAdded⟩ := arithmetic_frame _ s live _ addAllowed
  obtain ⟨pcAdvance, memAdvance, liveAdvanced, regsAdvanced⟩ := advance_block added liveAdded
  obtain ⟨liveEnd, memEnd, pcEnd, regsEnd⟩ := arithmetic_frame _ advanced liveAdvanced _ restAllowed
  have lenAdd : (blockAdd.map Instr.len).sum = 12 := by decide +kernel
  have lenRest : ((blockMultiply ++ blockFold).map Instr.len).sum = 114 := by decide +kernel
  have originally (r : GPR) (kept : r ∈ preservedWork) : added.regs.get r = s.regs.get r := regsAdded r kept
  have resultRegs (r : GPR) (publicReg : r ∈ preservedWork) :
      out.regs.get r = (((s.regs.set .rsi (s.regs.get .rsi + 16#64)).set .rcx (s.regs.get .rcx - 16#64))).get r := by
    rw [regsEnd r publicReg, regsAdvanced]
    by_cases count : r = .rcx
    · subst r
      simp [Regs.get_set_same, originally .rcx (by simp [preservedWork])]
    · by_cases source : r = .rsi
      · subst r
        simp [Regs.get_set_ne, Regs.get_set_same, originally .rsi (by simp [preservedWork])]
      · simp [Regs.get_set_ne, Ne.symm count, Ne.symm source, originally _ publicReg]
  have whole : execute arithmeticPath s = out := by simp only [arithmeticPath, execute_append, added, advanced, out]
  dsimp only
  rw [whole]
  refine ⟨?_, memEnd.trans (memAdvance.trans memAdded), liveEnd,
    ?_, ?_, ?_⟩
  · rw [pcEnd, pcAdvance, pcAdded, lenAdd, lenRest, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · simpa [Regs.get_set_ne] using resultRegs .rsi (by simp [preservedWork])
  · simpa using resultRegs .rcx (by simp [preservedWork])
  · intro r kept a b c
    have untouched : r ∈ preservedWork ∧ r ≠ .rsi ∧ r ≠ .rcx := by
      simp only [setupKept, List.mem_cons, List.not_mem_nil, or_false] at kept
      rcases kept with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | contradiction | simp (config := {decide := true}) [preservedWork]
    rw [resultRegs r untouched.1, Regs.get_set_ne _ _ _ _ (Ne.symm untouched.2.2),
      Regs.get_set_ne _ _ _ _ (Ne.symm untouched.2.1)]

private theorem repeat_step (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.rip + 5#64 + (-196#64)) = true) :
    step repeatBlocks s = {s with rip := s.rip + 5#64 + (-196#64)} := by
  simp only [repeatBlocks, step, Op.lockIllegal, Op.anyLocked, Bool.false_and, Bool.false_eq_true, if_false,
    Cpu.stopped, live, Option.isSome_none, Cpu.setRipChecked, valid, if_true, Cpu.setRip]

private theorem repeat_effect (s : Cpu) (live : s.ms = none) (dest : canonical (s.rip - 191#64) = true) :
    execute [repeatBlocks] s = {s with rip := s.rip - 191#64} := by
  have same : s.rip + 5#64 + (-196#64) = s.rip - 191#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  change step repeatBlocks s = _
  rw [repeat_step s live (by rwa [same]), same]

attribute [local irreducible] cycleSetup arithmeticPath execute repeatBlocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8800000 in
theorem run_block_cycle (s : Cpu) (pad : Bool) (keys : BlockRegisters s pad)
    (live : s.ms = none) (targets : CycleTargets s) (nonzero : 0 < remaining s)
    (apart : ∀ i < remaining s, 16 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rsp).toNat) :
    CycleResult s (execute (blockCycle (remaining s)) s) pad := by
  generalize hReady : execute (cycleSetup (remaining s)) s = ready
  have input : CycleInput s ready := hReady ▸ cycle_setup s live targets nonzero apart
  generalize hComputed : execute arithmeticPath ready = computed
  have effects := arithmetic_effects ready input.live
  dsimp only at effects
  rw [hComputed] at effects
  obtain ⟨pc, memory, running, source, count, regs⟩ := effects
  let out := execute [repeatBlocks] computed
  have jump : computed.rip - 191#64 = s.rip := by
    rw [pc, input.pc, BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have finished : out = {computed with rip := s.rip} := by
    rw [← jump]
    exact repeat_effect computed running (jump.symm ▸ targets.test)
  have actual : execute (blockCycle (remaining s)) s = out := by
    unfold blockCycle
    rw [execute_append, execute_append, hReady, hComputed]
  have padRead : (byteView ready.mem).read64 (ready.regs.get .rsp + 16#64) = BitVec.ofNat 64 pad.toNat := by
    rw [input.regs .rsp (by simp [setupKept]), ← keys.padBit]
    apply read64_eq_of_cells
    intro j
    have distance : 16 ≤ (s.regs.get .rsp + 16#64 + BitVec.ofNat 64 j.val - s.regs.get .rsp).toNat := by
      rw [BitVec.add_assoc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      have := j.isLt
      omega
    simp only [byteView, Arm64.Memory.ofFn, input.frame _ distance]
  have h0 := input.regs .r11 (by simp [setupKept])
  have h1 := input.regs .rbx (by simp [setupKept])
  have scale := input.regs .rbp (by simp [setupKept])
  have hAcc : blockAccumulator ready = blockAccumulator s := by
    unfold blockAccumulator
    rw [input.regs .r8 (by simp [setupKept]), input.regs .r9 (by simp [setupKept]), input.regs .r10 (by simp [setupKept])]
  have calculated := advanced_arithmetic ready input.live pad padRead (h0.symm ▸ keys.lowKey) (h1.symm ▸ keys.highKey)
    (by rw [scale, h1]; exact keys.scaledKey) (by
      change blockAccumulator ready < _
      rw [hAcc]
      exact keys.reduced)
  change blockAccumulator (execute arithmeticPath ready) = _ at calculated
  rw [hComputed, h0, h1, ← blockAccumulator, hAcc, input.packed] at calculated
  have finalAcc : blockAccumulator out = foldedStep (s.regs.get .r11).toNat (s.regs.get .rbx).toNat
      (blockAccumulator s) (littleEndian (messageAt (byteView s.mem) (s.regs.get .rsi) (min (remaining s) 16))) pad := by
    rw [finished]
    exact calculated
  have hBound : blockAccumulator out < 4 * radix ^ 2 + radix := by
    rw [finalAcc, ← input.packed]
    exact foldedStep_bound _ _ _ _ pad keys.reduced (packWords_lt _ _) keys.lowKey keys.highKey
  have reg (r : GPR) (stable : r ∈ setupKept) (r8 : r ≠ .r8) (r9 : r ≠ .r9) (r10 : r ≠ .r10) :
      out.regs.get r = s.regs.get r := by
    rw [finished]
    exact (regs r stable r8 r9 r10).trans (input.regs r stable)
  have stays (r : GPR) (stable : r ∈ setupKept) (r8 : r ≠ .r8) (r9 : r ≠ .r9) (r10 : r ≠ .r10) :
      out.regs.get r = ready.regs.get r := by rw [finished]; exact regs r stable r8 r9 r10
  have returnMemory : out.mem = ready.mem := by rw [finished]; exact memory
  have stack := reg .rsp (by simp [setupKept]) (by decide) (by decide) (by decide)
  have key0 := reg .r11 (by simp [setupKept]) (by decide) (by decide) (by decide)
  have key1 := reg .rbx (by simp [setupKept]) (by decide) (by decide) (by decide)
  rw [actual]
  refine ⟨by rw [finished], by rw [finished]; exact running, ?_, ?_, stack,
    reg .rdi (by simp [setupKept]) (by decide) (by decide) (by decide), key0, key1, finalAcc,
    ?_, ⟨key0.symm ▸ keys.lowKey, key1.symm ▸ keys.highKey, ?_, ?_, hBound⟩⟩
  · rw [finished, remaining, count, input.count]
    split
    · rename_i full
      exact BitVec.toNat_sub_of_le (by simpa [remaining] using full)
    · rename_i short
      have empty : remaining s - 16 = 0 := by omega
      rw [empty]
      decide
  · rw [finished, source, input.source]
  · intro p outside
    rw [returnMemory]
    exact input.frame p outside
  · rw [reg .rbp (by simp [setupKept]) (by decide) (by decide) (by decide), key1]
    exact keys.scaledKey
  · rw [returnMemory, stays .rsp (by simp [setupKept]) (by decide) (by decide) (by decide)]
    exact padRead

end Crypto.Poly1305.X86_64
