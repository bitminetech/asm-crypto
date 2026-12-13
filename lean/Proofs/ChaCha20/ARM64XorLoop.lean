import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.ARM64XorChunk
import Proofs.ChaCha20.XorMemory

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

def CopyWidth.control : CopyWidth → List Arm64.Instr
  | .word => xorWordControl
  | .byte => xorByteControl

def CopyWidth.limit (w : CopyWidth) (cpu : Arm64.State) : Nat :=
  match w with
  | .word => 64
  | .byte => (cpu.readReg64 .x24).toNat

def CopyWidth.start : CopyWidth → Nat
  | .word => xorBodyOffset + 0x64
  | .byte => xorBodyOffset + 0x94

def CopyWidth.code (w : CopyWidth) : List Arm64.Instr := xorSliceCode w ++ w.control

theorem CopyWidth.fragment (w : CopyWidth) : checkFragment w.start w.code = true := by
  cases w
  · exact xor_slice_fragments.2
  · exact xor_slice_fragments.1

private theorem copiedByte (m : Arm64.Memory) (src stream dst : Address) :
    CopyWidth.byte.resultMemory m src stream dst = xorByte m src stream dst := by
  have low (x y : BitVec 8) :
      ((x.zeroExtend 64 ^^^ y.zeroExtend 64).truncate 8) = x ^^^ y := by bv_kernel
  simp [CopyWidth.resultMemory, CopyWidth.memoryWidth, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, xorByte, low]

private theorem copiedWord (m : Arm64.Memory) (src stream dst : Address) :
    CopyWidth.word.resultMemory m src stream dst = xorWord m src stream dst := rfl

theorem CopyWidth.result (w : CopyWidth) (m : Arm64.Memory) (src stream dst : Address) :
    XorWrites src stream dst w.bytes m (w.resultMemory m src stream dst) := by
  cases w
  · rw [copiedByte]
    exact singleByteWrites m src stream dst
  · exact singleWordWrites m src stream dst

private theorem read_after_copy (w : CopyWidth) (m : Arm64.Memory) (src stream dst addr : Address)
    (n : Nat) (read : m.canRead addr n = true) :
    (w.resultMemory m src stream dst).canRead addr n = true := by
  cases w
  · rw [copiedByte]
    exact canRead_write8 _ _ _ _ _ read
  · exact canRead_write64 _ _ _ _ _ read

private theorem write_after_copy (w : CopyWidth) (m : Arm64.Memory) (src stream dst addr : Address)
    (n : Nat) : (w.resultMemory m src stream dst).canWrite addr n = m.canWrite addr n := by
  cases w
  · rw [copiedByte]
    simp [xorByte]
  · simp [copiedWord, xorWord]

structure SliceFrame (width : CopyWidth) (cpu out : Arm64.State) : Prop where
  bytes : XorWrites (sourceAddr cpu) (streamAddr cpu) (targetAddr cpu) width.bytes cpu.mem out.mem
  memory : out.mem = width.resultMemory cpu.mem (sourceAddr cpu) (streamAddr cpu) (targetAddr cpu)
  pc : out.pc = cpu.pc + if (out.readReg64 .x9).toNat < width.limit cpu then 0#64 else 28#64
  stack : out.sp = cpu.sp
  index : out.readReg64 .x9 = cpu.readReg64 .x9 + BitVec.ofNat 64 width.bytes
  status : out.status = cpu.status
  registers : nonvolatile out = nonvolatile cpu

private theorem preserved_source {a b : Arm64.State} (rel : nonvolatile a = nonvolatile b) :
    a.readReg64 .x22 = b.readReg64 .x22 := congrFun rel 4

private theorem preserved_target {a b : Arm64.State} (rel : nonvolatile a = nonvolatile b) :
    a.readReg64 .x23 = b.readReg64 .x23 := congrFun rel 5

private theorem preserved_count {a b : Arm64.State} (rel : nonvolatile a = nonvolatile b) :
    a.readReg64 .x24 = b.readReg64 .x24 := congrFun rel 6

private theorem preserved_limit (w : CopyWidth) {a b : Arm64.State} (rel : nonvolatile a = nonvolatile b) :
    w.limit a = w.limit b := by
  cases w
  · unfold CopyWidth.limit
    rw [preserved_count rel]
  · rfl

private theorem combined_effect (width : CopyWidth) (cpu : Arm64.State) (entry : SliceEntry width cpu) :
    SliceFrame width cpu (runDecoded width.code cpu) := by
  let mid := runDecoded (xorSliceCode width) cpu
  let out := runDecoded width.control mid
  have effect := xor_slice_effect width cpu entry
  change mid.mem = _ ∧ mid.pc = _ ∧ mid.status = _ ∧ mid.sp = _ ∧ mid.readReg64 .x9 = _
    ∧ nonvolatile mid = _ at effect
  have ctl :
      out.pc = mid.pc + (if (mid.readReg64 .x9).toNat < width.limit mid then -20#64 else 8#64) ∧
      out.sp = mid.sp ∧ out.mem = mid.mem ∧ out.status = mid.status ∧
      nonvolatile out = nonvolatile mid ∧ out.readReg64 .x9 = mid.readReg64 .x9 := by
    cases width
    · exact byte_control_effect mid
    · exact word_control_effect mid
  rw [CopyWidth.code, run_append]
  change SliceFrame width cpu out
  have memory := ctl.2.2.1.trans effect.1
  refine ⟨by rw [memory]; exact width.result _ _ _ _, memory, ?_, ctl.2.1.trans effect.2.2.2.1,
    ctl.2.2.2.2.2.trans effect.2.2.2.2.1, ctl.2.2.2.1.trans effect.2.2.1,
    ctl.2.2.2.2.1.trans effect.2.2.2.2.2⟩
  rw [ctl.1, effect.2.1, ctl.2.2.2.2.2, preserved_limit width effect.2.2.2.2.2]
  split <;> simp [BitVec.add_assoc]

private theorem advance_addresses (w : CopyWidth) {cpu out : Arm64.State} (shape : SliceFrame w cpu out) :
    sourceAddr out = atByte (sourceAddr cpu) w.bytes ∧
    streamAddr out = atByte (streamAddr cpu) w.bytes ∧
    targetAddr out = atByte (targetAddr cpu) w.bytes := by
  simp [sourceAddr, targetAddr, streamAddr, atByte, shape.index, shape.stack,
    preserved_source shape.registers, preserved_target shape.registers, BitVec.add_assoc]

structure CopyEntry (w : CopyWidth) (n : Nat) (cpu : Arm64.State) : Prop where
  aligned : cpu.spAligned = true
  remaining : (cpu.readReg64 .x9).toNat + w.bytes * n = w.limit cpu
  bounded : w.limit cpu ≤ 64
  readable : ∀ i < n,
    cpu.mem.canRead (atByte (sourceAddr cpu) (w.bytes * i)) w.bytes = true
  streamReadable : ∀ i < n,
    cpu.mem.canRead (atByte (streamAddr cpu) (w.bytes * i)) w.bytes = true
  writable : ∀ i < n,
    cpu.mem.canWrite (atByte (targetAddr cpu) (w.bytes * i)) w.bytes = true
  separateSource : ∀ i < w.bytes * n, ∀ j < w.bytes * n,
    atByte (sourceAddr cpu) i ≠ atByte (targetAddr cpu) j
  separateStream : ∀ i < w.bytes * n, ∀ j < w.bytes * n,
    atByte (streamAddr cpu) i ≠ atByte (targetAddr cpu) j

private theorem CopyEntry.takeStep {w : CopyWidth} {n : Nat} {cpu out : Arm64.State}
    (entry : CopyEntry w (n + 1) cpu) (shape : SliceFrame w cpu out) : CopyEntry w n out := by
  obtain ⟨source, stream, target⟩ := advance_addresses w shape
  have width : 0 < w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  have remaining := entry.remaining
  have limit := entry.bounded
  rw [Nat.mul_succ] at remaining
  have le : w.bytes + w.bytes * n ≤ 64 := by omega
  have numeric : (out.readReg64 .x9).toNat = (cpu.readReg64 .x9).toNat + w.bytes := by
    rw [shape.index, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w.bytes < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simpa only [Arm64.State.spAligned, shape.stack] using entry.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [numeric, preserved_limit _ shape.registers]
    omega
  · rwa [preserved_limit _ shape.registers]
  · intro i hi
    rw [source, atByte_add, shape.memory, Nat.add_comm w.bytes, ← Nat.mul_succ]
    exact read_after_copy _ _ _ _ _ _ _ (entry.readable (i + 1) (by omega))
  · intro i hi
    rw [stream, atByte_add, shape.memory, Nat.add_comm w.bytes, ← Nat.mul_succ]
    exact read_after_copy _ _ _ _ _ _ _ (entry.streamReadable (i + 1) (by omega))
  · intro i hi
    rw [target, atByte_add, shape.memory, write_after_copy, Nat.add_comm w.bytes, ← Nat.mul_succ]
    exact entry.writable (i + 1) (by omega)
  · intro i hi j hj
    rw [source, target, atByte_add, atByte_add]
    exact entry.separateSource _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)
  · intro i hi j hj
    rw [stream, target, atByte_add, atByte_add]
    exact entry.separateStream _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)

def runCopy (w : CopyWidth) : Nat → Arm64.State → Arm64.State
  | 0, cpu => cpu
  | n + 1, cpu => runCopy w n (runDecoded w.code cpu)

def copyPath (w : CopyWidth) (n : Nat) := (List.replicate n w.code).flatten

private theorem disjoint_distance (p q : Address) (n : Nat) (separate : ∀ j < n, p ≠ atByte q j) :
    n ≤ (p - q).toNat := by
  by_contra! overlap
  exact separate _ overlap (address_reconstruct q p).symm

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem copy_effect {w : CopyWidth} {n : Nat} (cpu : Arm64.State) (entry : CopyEntry w n cpu) :
    let out := runCopy w n cpu
    XorWrites (sourceAddr cpu) (streamAddr cpu) (targetAddr cpu) (w.bytes * n) cpu.mem out.mem ∧
    out.sp = cpu.sp ∧ out.status = cpu.status ∧ nonvolatile out = nonvolatile cpu ∧
    out.pc = cpu.pc + (if n = 0 then 0#64 else 28#64) ∧
    (out.readReg64 .x9).toNat = w.limit cpu := by
  induction n generalizing cpu with
  | zero =>
    refine ⟨⟨fun i impossible => by simpa using impossible, fun _ _ => rfl⟩,
      rfl, rfl, rfl, by simp [runCopy], ?_⟩
    simpa [runCopy] using entry.remaining
  | succ n ih =>
    let next := runDecoded w.code cpu
    have effect : SliceFrame w cpu next := combined_effect w cpu
      ⟨entry.aligned, by simpa [atByte] using entry.readable 0 (by omega),
        by simpa [atByte] using entry.streamReadable 0 (by omega),
        by simpa [atByte] using entry.writable 0 (by omega)⟩
    have nextEntry := entry.takeStep effect
    have tail := ih next nextEntry
    obtain ⟨source, stream, target⟩ := advance_addresses w effect
    refine ⟨?_, tail.2.1.trans effect.stack, tail.2.2.1.trans effect.status,
      tail.2.2.2.1.trans effect.registers, ?_,
      tail.2.2.2.2.2.trans (preserved_limit _ effect.registers)⟩
    · change XorWrites _ _ _ _ _ (runCopy w n next).mem
      have suffix := tail.1
      change XorWrites (sourceAddr next) (streamAddr next) (targetAddr next) _ _ _ at suffix
      rw [source, stream, target] at suffix
      have remaining := entry.remaining
      rw [Nat.mul_succ] at remaining
      have limit := entry.bounded
      have joined := effect.bytes.append suffix (by omega) (fun j hj => disjoint_distance _ _ _ (fun k hk =>
          entry.separateSource _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)))
        (fun j hj => disjoint_distance _ _ _ (fun k hk =>
          entry.separateStream _ (by rw [Nat.mul_succ]; omega) _ (by rw [Nat.mul_succ]; omega)))
      simpa only [Nat.mul_succ, Nat.add_comm w.bytes] using joined
    · change (runCopy w n next).pc = _
      have after := nextEntry.remaining
      rw [preserved_limit _ effect.registers] at after
      have widthPos : 0 < w.bytes := by cases w <;> decide
      rw [tail.2.2.2.2.1, effect.pc]
      cases n with
      | zero => simp [show ¬(next.readReg64 .x9).toNat < w.limit cpu by omega] at *
      | succ n =>
        have positive : 0 < w.bytes * (n + 1) := Nat.mul_pos widthPos (by omega)
        simp [show (next.readReg64 .x9).toNat < w.limit cpu by omega, BitVec.add_assoc]

private theorem firstSlice {w : CopyWidth} {n : Nat} {cpu : Arm64.State}
    (entry : CopyEntry w (n + 1) cpu) : SliceEntry w cpu :=
  ⟨entry.aligned, by simpa [atByte] using entry.readable 0 (by omega),
    by simpa [atByte] using entry.streamReadable 0 (by omega),
    by simpa [atByte] using entry.writable 0 (by omega)⟩

theorem copy_grants {w : CopyWidth} {n : Nat} {cpu : Arm64.State} (entry : CopyEntry w n cpu) :
    let out := runCopy w n cpu
    (∀ a z, cpu.mem.canRead a z = true → out.mem.canRead a z = true) ∧
    (∀ a z, out.mem.canWrite a z = cpu.mem.canWrite a z) := by
  induction n generalizing cpu with
  | zero =>
    exact ⟨fun _ _ h => h, fun _ _ => rfl⟩
  | succ n ih =>
    let next := runDecoded w.code cpu
    have shape : SliceFrame w cpu next := combined_effect w cpu (firstSlice entry)
    have rest := ih (entry.takeStep shape)
    refine ⟨fun a z h => rest.1 a z ?_, fun a z => (rest.2 a z).trans ?_⟩
    · rw [shape.memory]
      exact read_after_copy _ _ _ _ _ _ _ h
    · rw [shape.memory, write_after_copy]

set_option maxHeartbeats 1500000 in
theorem copy_replay {w : CopyWidth} {n : Nat} {base : Address} {cpu : Arm64.State}
    (entry : CopyEntry w n cpu) (pc : cpu.pc = base + BitVec.ofNat 64 w.start)
    (live : cpu.status = .Running) (loaded : (program base).CodeLoaded cpu.mem) :
    ∃ events, Replay base cpu (copyPath w n) events (runCopy w n cpu) ∧
      (program base).CodeLoaded (runCopy w n cpu).mem := by
  induction n generalizing cpu with
  | zero => exact ⟨[], .nil cpu live, loaded⟩
  | succ n ih =>
    let next := runDecoded w.code cpu
    have shape : SliceFrame w cpu next := combined_effect w cpu (firstSlice entry)
    have liveNext := shape.status.trans live
    obtain ⟨events, first, loadedNext⟩ := fragment_replay w.fragment pc loaded liveNext
    cases n with
    | zero =>
      simpa [copyPath, runCopy] using
        (show ∃ e, Replay base cpu w.code e next ∧ (program base).CodeLoaded next.mem from
          ⟨events, first, loadedNext⟩)
    | succ n =>
      have nextEntry := entry.takeStep shape
      have remaining := nextEntry.remaining
      rw [preserved_limit _ shape.registers] at remaining
      have width : 0 < w.bytes := by cases w <;> decide
      have positive : 0 < w.bytes * (n + 1) := Nat.mul_pos width (by omega)
      have again : next.pc = base + BitVec.ofNat 64 w.start := by
        rw [shape.pc, if_pos (by omega), BitVec.add_zero, pc]
      obtain ⟨suffix, later, valid⟩ := ih nextEntry again liveNext loadedNext
      refine ⟨events ++ suffix, ?_, valid⟩
      simpa only [copyPath, List.replicate_succ, List.flatten_cons, runCopy] using first.append later

end Crypto.ChaCha20.ARM64
