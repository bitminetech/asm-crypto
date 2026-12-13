import Proofs.ARM64.SHAObservedSteps
import Proofs.ARM64.ImportedInstructionLocality

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (CellsOnRange SameCellsOn CPUState CPUOverlay CPUProjection GlobalTail
  canRead_cells_eq canWrite_cells_eq readSized_cells_eq sameCells_writeSized
  locality_projection_CPUState locality_projection_overlay locality_state_of_projection)

private theorem cells_prefix {left right : Arm64.Memory} {addr : BitVec 64} {n k : Nat}
    (range : CellsOnRange left right addr n) (bound : k ≤ n) : CellsOnRange left right addr k :=
  fun i hi => range i (Nat.lt_of_lt_of_le hi bound)

private theorem cells_slice {left right : Arm64.Memory} {addr : BitVec 64} {n off width : Nat}
    (range : CellsOnRange left right addr n) (bound : off + width ≤ n) :
    CellsOnRange left right (addr + BitVec.ofNat 64 off) width := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact range (off+i) (by omega)

private theorem simd_read_agrees (size : Arm64.SimdMemSize) (left right : Arm64.Memory)
    (addr : BitVec 64) (range : CellsOnRange left right addr size.bytes) :
    left.readSimdSized size addr = right.readSimdSized size addr := by
  cases size with
  | D64 =>
    have low := readSized_cells_eq left right addr .X64 false range
    simpa only [Arm64.Memory.readSimdSized, Arm64.Memory.readSized] using congrArg (BitVec.zeroExtend 128) low
  | Q128 =>
    have low := readSized_cells_eq left right addr .X64 false (cells_prefix range (by decide))
    have high := readSized_cells_eq left right (addr + 8#64) .X64 false (cells_slice range (by decide))
    simp only [Arm64.Memory.readSized] at low high
    simp only [Arm64.Memory.readSimdSized, Arm64.Memory.read128, low, high]
  | B8 =>
    have low := readSized_cells_eq left right addr .B8 false range
    simpa [Arm64.Memory.readSimdSized, Arm64.Memory.readSized, BitVec.zeroExtend] using
      congrArg (BitVec.setWidth 128) low
  | H16 =>
    have low := readSized_cells_eq left right addr .H16 false range
    simpa [Arm64.Memory.readSimdSized, Arm64.Memory.readSized, BitVec.zeroExtend] using
      congrArg (BitVec.setWidth 128) low
  | S32 =>
    have low := readSized_cells_eq left right addr .W32 false range
    simpa [Arm64.Memory.readSimdSized, Arm64.Memory.readSized, BitVec.zeroExtend] using
      congrArg (BitVec.setWidth 128) low

private theorem simd_writes_agree {P : BitVec 64 → Prop} (size : Arm64.SimdMemSize)
    (left right : Arm64.Memory) (same : SameCellsOn P left right) (n : Nat)
    (regs : BitVec 5 → BitVec 128) (dest : BitVec 5) (addr : BitVec 64) :
    SameCellsOn P (Arm64.simdStoreRegs size regs n dest addr left)
      (Arm64.simdStoreRegs size regs n dest addr right) := by
  induction n generalizing dest addr left right with
  | zero => exact same
  | succ n ih =>
    simp only [Arm64.simdStoreRegs]
    apply ih
    cases size <;> simp only [Arm64.Memory.writeSimdSized, Arm64.Memory.write128]
    case B8 => exact Crypto.ARM64.Imported.sameCells_write8 same addr _
    case H16 =>
      simpa [Arm64.Memory.writeSized, BitVec.truncate] using
        sameCells_writeSized same .H16 addr ((regs dest).truncate 64)
    case S32 =>
      simpa [Arm64.Memory.writeSized, BitVec.truncate] using
        sameCells_writeSized same .W32 addr ((regs dest).truncate 64)
    case D64 => exact sameCells_writeSized same .X64 _ ((regs dest).truncate 64)
    case Q128 =>
      exact sameCells_writeSized
        (sameCells_writeSized same .X64 _ ((regs dest).extractLsb' 0 64)) .X64 _ ((regs dest).extractLsb' 64 64)

@[local simp] private theorem setMem_writeV (s : Arm64.State) (m : Arm64.Memory) (r : BitVec 5) (v : BitVec 128) :
    (s.setMem m).writeVReg128 r v = (s.writeVReg128 r v).setMem m := rfl

private theorem simd_loads_agree (size : Arm64.SimdMemSize) (left right : Arm64.Memory)
    (n : Nat) (r : BitVec 5) (addr : BitVec 64) (s : Arm64.State)
    (range : CellsOnRange left right addr (n * size.bytes)) :
    Arm64.simdLoadRegs size right n r addr (s.setMem right) =
      (Arm64.simdLoadRegs size left n r addr s).setMem right := by
  induction n generalizing r addr s with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.simdLoadRegs, setMem_writeV]
    have head := simd_read_agrees size left right addr (cells_prefix range (by rw [Nat.succ_mul]; omega))
    rw [← head]
    exact ih _ _ _ (cells_slice range (by rw [Nat.succ_mul]; omega))

private theorem simd_load_mem (size : Arm64.SimdMemSize) (m : Arm64.Memory) (n : Nat)
    (r : BitVec 5) (addr : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs size m n r addr s).mem = s.mem := by
  induction n generalizing r addr s with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.simdLoadRegs, ih]
    rfl

private theorem align_setMem (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    Arm64.checkRegSPAligned (s.setMem m) r = Arm64.checkRegSPAligned s r := by cases r <;> rfl

set_option maxRecDepth 12000 in
private theorem simd_multiple_locality (P : BitVec 64 → Prop)
    (load q : Bool) (size : BitVec 2) (n : Nat) (r : Arm64.Reg) (post : Bool) (rm dest : BitVec 5)
    (s : Arm64.State) (m : Arm64.Memory) (same : SameCellsOn P s.mem m)
    (range : CellsOnRange s.mem m (s.readReg64 r) (n * (Arm64.SimdMemSize.ofQ q).bytes)) :
    let i := Arm64.Instr.simdLdSt1Multi load q size n r post rm dest
    let serial := Arm64.execInstWithSvc Arm64.noSyscalls i s
    let resumed := Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem m)
    CPUState serial = CPUState resumed ∧ SameCellsOn P serial.mem resumed.mem := by
  have reads := (canRead_cells_eq s.mem m _ _ range).symm
  have writes := (canWrite_cells_eq s.mem m _ _ range).symm
  have loaded := simd_loads_agree (Arm64.SimdMemSize.ofQ q) s.mem m n dest (s.readReg64 r) s range
  have stores := simd_writes_agree (Arm64.SimdMemSize.ofQ q) s.mem m same n s.readVReg128 dest (s.readReg64 r)
  simp only [Arm64.execInstWithSvc, align_setMem, Crypto.ARM64.Imported.locality_mem_setMem,
    Crypto.ARM64.Imported.locality_read_setMem, reads, writes, loaded]
  repeat' split
  all_goals simp only [CPUState, Arm64.State.setMem, Arm64.State.advancePC,
    Crypto.ARM64.Imported.locality_mem_writeReg64, Crypto.ARM64.Imported.locality_mem_status,
    simd_load_mem, true_and]
  all_goals first | exact same | exact stores | exact ⟨rfl, same⟩ | exact ⟨rfl, stores⟩

@[local simp] private theorem setMem_simd_result (s : Arm64.State) (m : Arm64.Memory) (d : BitVec 5)
    (r : Except String (BitVec 128)) :
    Arm64.applySimdResult (s.setMem m) d r = (Arm64.applySimdResult s d r).setMem m := by
  cases r <;> rfl

@[local simp] private theorem setMem_simd_sat_result (s : Arm64.State) (m : Arm64.Memory) (d : BitVec 5)
    (r : Except String (BitVec 128)) (flags : Option (BitVec 32)) :
    Arm64.applySimdSatResult (s.setMem m) d r flags =
      (Arm64.applySimdSatResult s d r flags).setMem m := by
  cases r <;> cases flags <;> rfl

@[local simp] private theorem setMem_readV (s : Arm64.State) (m : Arm64.Memory) (r : BitVec 5) :
    (s.setMem m).readVReg128 r = s.readVReg128 r := rfl

set_option maxRecDepth 16384 in
private theorem pure_simd_setMem (i : Arm64.Instr) (pure_ : isSimdPure i = true)
    (s : Arm64.State) (m : Arm64.Memory) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem m) =
      (Arm64.execInstWithSvc Arm64.noSyscalls i s).setMem m := by
  cases i <;> simp only [isSimdPure, Bool.false_eq_true] at pure_
  case cryptoSha2Reg => exact setMem_simd_result _ _ _ _
  case cryptoSha3Reg => exact setMem_simd_result _ _ _ _
  case simdThreeSame q u size rm opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at pure_
    obtain ⟨⟨⟨hq,hu⟩,hs⟩,h⟩ := pure_
    have hu' : u = false := by cases u <;> simp_all
    subst q u size
    rcases h with h | h
    · subst opcode; rfl
    · subst opcode; rfl
  case simdTwoRegMisc q u size opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pure_
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := pure_
    rfl

private theorem pure_simd_memory (i : Arm64.Instr) (pure_ : isSimdPure i = true) (s : Arm64.State) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem = s.mem := by
  have h := congrArg Arm64.State.mem (pure_simd_setMem i pure_ s s.mem)
  simpa only [Crypto.ARM64.Imported.locality_setMem_self, Crypto.ARM64.Imported.locality_mem_setMem] using h

def InFootprint (P : BitVec 64 → Prop) (i : Arm64.Instr) (s : Arm64.State) : Prop :=
  ∀ access ∈ dataAccesses i s, ∀ j, j < access.bytes → P (access.address + BitVec.ofNat 64 j)

set_option maxRecDepth 16384 in
theorem instruction_memory_locality (P : BitVec 64 → Prop)
    (i : Arm64.Instr) (local_ : localInstruction i = true) (s : Arm64.State) (m : Arm64.Memory)
    (same : SameCellsOn P s.mem m) (access : InFootprint P i s) :
    let serial := Arm64.execInstWithSvc Arm64.noSyscalls i s
    let resumed := Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem m)
    CPUState serial = CPUState resumed ∧ SameCellsOn P serial.mem resumed.mem := by
  by_cases pure_ : isSimdPure i = true
  · exact Crypto.ARM64.Imported.locality_of_readonly P s m same (Arm64.execInstWithSvc Arm64.noSyscalls i)
      (pure_simd_setMem i pure_ s m) (pure_simd_memory i pure_ s)
  cases i <;> simp only [localInstruction, Bool.false_eq_true, isSimdPure, not_true_eq_false] at local_ pure_
  case neg.simdLdSt1Multi load q sz n r post rm dest =>
    apply simd_multiple_locality P load q sz n r post rm dest s m same
    intro j hj
    apply same
    exact access ⟨!load, s.readReg64 r, n * (Arm64.SimdMemSize.ofQ q).bytes⟩ (by simp [dataAccesses]) j hj
  case neg.ret r =>
    exact Crypto.ARM64.Imported.permitted_memory_locality P (.ret r) rfl s m same access
  all_goals first
    | exact Crypto.ARM64.Imported.permitted_memory_locality P _ rfl s m same access
    | exact False.elim (pure_ local_)

@[local simp] private theorem overlay_readV (s globals : Arm64.State) (r : BitVec 5) :
    (CPUOverlay s globals).readVReg128 r = s.readVReg128 r := rfl

@[local simp] private theorem overlay_writeV (s globals : Arm64.State) (r : BitVec 5) (value : BitVec 128) :
    (CPUOverlay s globals).writeVReg128 r value = CPUOverlay (s.writeVReg128 r value) globals := rfl

private theorem overlay_simdLoadRegs (s globals : Arm64.State) (m : Arm64.Memory)
    (size : Arm64.SimdMemSize) (n : Nat) (r : BitVec 5) (addr : BitVec 64) :
    Arm64.simdLoadRegs size m n r addr (CPUOverlay s globals) =
      CPUOverlay (Arm64.simdLoadRegs size m n r addr s) globals := by
  induction n generalizing s r addr with
  | zero => rfl
  | succ n ih => simp only [Arm64.simdLoadRegs, overlay_writeV, ih]

private theorem overlay_align (s globals : Arm64.State) (r : Arm64.Reg) :
    Arm64.checkRegSPAligned (CPUOverlay s globals) r = Arm64.checkRegSPAligned s r := by
  cases r <;> rfl

private theorem overlay_simdResult (s globals : Arm64.State) (r : BitVec 5) (res : Except String (BitVec 128)) :
    Arm64.applySimdResult (CPUOverlay s globals) r res = CPUOverlay (Arm64.applySimdResult s r res) globals := by
  cases res <;> rfl

set_option maxRecDepth 16384 in
private theorem overlay_simdPure (i : Arm64.Instr) (pure_ : isSimdPure i = true) (s globals : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (CPUOverlay s globals) =
      CPUOverlay (Arm64.execInstWithSvc Arm64.noSyscalls i s) globals := by
  cases i <;> simp only [isSimdPure, Bool.false_eq_true] at pure_
  case cryptoSha2Reg => exact overlay_simdResult _ _ _ _
  case cryptoSha3Reg => exact overlay_simdResult _ _ _ _
  case simdThreeSame q u size rm opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at pure_
    obtain ⟨⟨⟨hq,hu⟩,hs⟩,h⟩ := pure_
    have hu' : u = false := by cases u <;> simp_all
    subst q u size
    rcases h with h | h
    · subst opcode; rfl
    · subst opcode; rfl
  case simdTwoRegMisc q u size opcode rn rd =>
    simp only [Bool.and_eq_true, beq_iff_eq] at pure_
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := pure_
    rfl

set_option maxRecDepth 16384 in
theorem instruction_overlay (i : Arm64.Instr) (local_ : localInstruction i = true) (s globals : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls i (CPUOverlay s globals) =
      CPUOverlay (Arm64.execInstWithSvc Arm64.noSyscalls i s) globals := by
  by_cases pure_ : isSimdPure i = true
  · exact overlay_simdPure i pure_ s globals
  cases i <;> simp only [localInstruction, isSimdPure, Bool.false_eq_true, not_true_eq_false] at local_ pure_
  case neg.simdLdSt1Multi load q sz n r post rm dest =>
    simp only [Arm64.execInstWithSvc, overlay_align, Crypto.ARM64.Imported.locality_overlay_read64,
      Crypto.ARM64.Imported.locality_overlay_mem, Crypto.ARM64.Imported.locality_overlay_if,
      Crypto.ARM64.Imported.locality_overlay_setStatus, overlay_simdLoadRegs,
      Crypto.ARM64.Imported.locality_overlay_write64, Crypto.ARM64.Imported.locality_overlay_advance,
      Crypto.ARM64.Imported.locality_overlay_setMem]
    rfl
  all_goals first
    | exact Crypto.ARM64.Imported.permitted_global_overlay _ rfl s globals
    | exact False.elim (pure_ local_)

theorem instruction_projected_locality (P : BitVec 64 → Prop) (i : Arm64.Instr)
    (local_ : localInstruction i = true) (s t : Arm64.State)
    (cpu : CPUProjection s = CPUProjection t) (same : SameCellsOn P s.mem t.mem)
    (access : InFootprint P i s) :
    let serial := Arm64.execInstWithSvc Arm64.noSyscalls i s
    let resumed := Arm64.execInstWithSvc Arm64.noSyscalls i t
    CPUProjection serial = CPUProjection resumed ∧ SameCellsOn P serial.mem resumed.mem := by
  let step := Arm64.execInstWithSvc Arm64.noSyscalls i
  have orig := locality_state_of_projection s t cpu
  have next : step t = CPUOverlay (step (s.setMem t.mem)) t := by
    exact (congrArg step orig).trans (instruction_overlay i local_ _ _)
  obtain ⟨hCPU,hMem⟩ := instruction_memory_locality P i local_ s t.mem same access
  refine ⟨?_, ?_⟩
  · change CPUProjection (step s) = CPUProjection (step t)
    rw [next, locality_projection_overlay]
    exact (locality_projection_CPUState _).symm.trans
      ((congrArg CPUProjection hCPU).trans (locality_projection_CPUState _))
  · change SameCellsOn P (step s).mem (step t).mem
    rw [next, Crypto.ARM64.Imported.locality_overlay_mem]
    exact hMem

private theorem simd_store_perm (size : Arm64.SimdMemSize) (read : BitVec 5 → BitVec 128)
    (n : Nat) (dest : BitVec 5) (addr p : BitVec 64) (m : Arm64.Memory) :
    (Arm64.simdStoreRegs size read n dest addr m).perm p = m.perm p := by
  induction n generalizing dest addr m with
  | zero => rfl
  | succ n ih =>
    rw [Arm64.simdStoreRegs, ih]
    cases size <;> simp [Arm64.Memory.writeSimdSized, Arm64.Memory.write128, Arm64.Memory.write64, Arm64.Memory.write16]

set_option maxRecDepth 16384 in
theorem instruction_preserves_permissions (i : Arm64.Instr) (local_ : localInstruction i = true)
    (s : Arm64.State) (p : BitVec 64) :
    (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.perm p = s.mem.perm p := by
  by_cases pure_ : isSimdPure i = true
  · rw [pure_simd_memory i pure_ s]
  cases i <;> simp only [localInstruction, Bool.false_eq_true, isSimdPure, not_true_eq_false] at local_ pure_
  case neg.simdLdSt1Multi load q sz n r post rm dest =>
    simp only [Arm64.execInstWithSvc]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setStatus, Arm64.State.setMem,
      Arm64.State.writeReg64, simd_load_mem, simd_store_perm]
  all_goals first
    | exact Crypto.ARM64.Imported.permitted_preserves_permissions _ rfl s p
    | exact False.elim (pure_ local_)

set_option maxRecDepth 16384 in
theorem instruction_accesses_allowed (i : Arm64.Instr) (local_ : localInstruction i = true)
    (s : Arm64.State) (after : (Arm64.execInstWithSvc Arm64.noSyscalls i s).status = .Running) :
    ∀ a ∈ dataAccesses i s, Crypto.ARM64.Imported.DataAccess.Allowed s.mem a := by
  cases i <;> simp only [localInstruction, isSimdPure, Bool.false_eq_true] at local_
  case simdLdSt1Multi load q sz n r post rm dest =>
    intro a member
    simp only [dataAccesses, List.mem_singleton] at member
    subst a
    cases load <;> simp only [Crypto.ARM64.Imported.DataAccess.Allowed, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_true, if_false]
    all_goals simp only [Arm64.execInstWithSvc] at after
    all_goals repeat' split at after
    all_goals simp_all [Arm64.State.setStatus]
  all_goals first
    | exact Crypto.ARM64.Imported.permitted_accesses_allowed _ s rfl after
    | simp [dataAccesses, Crypto.ARM64.Imported.dataAccesses]

end Crypto.ARM64.SHA
