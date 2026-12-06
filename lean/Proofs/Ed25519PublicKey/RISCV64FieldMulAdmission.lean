import Proofs.Ed25519PublicKey.RISCV64FieldAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op execute dataEvents dataEvents_append execute_append)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.X25519.Mul.RISCV64

private abbrev leaf := FieldOperation.mul

structure FieldMulBytes (s : CPU) : Prop extends FieldBytes s where
  scratchRead : s.mem.canRead (stackBase s) 64 = true
  scratchWrite : s.mem.canWrite (stackBase s) 64 = true
  scratchAligned : (stackBase s).toNat % 8 = 0
  scratchRAM : RAMWindow (stackBase s) 64

private theorem mulPrefixMemory (s : CPU) :
    let a := execute [allocate] s
    let p := execute loadPrefix a
    a.mem = s.mem ∧ a.reg 11#5 = s.reg 11#5 ∧ a.reg 12#5 = s.reg 12#5 ∧
      p.mem = s.mem ∧ p.reg 12#5 = s.reg 12#5 := by
  simp (config := {decide := true}) [allocate, loadPrefix, execute, Crypto.X25519.Add.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

private theorem mulTailInputs (s : CPU) :
    dataEvents [loadLeftRegister, loadRightRegister] s =
      [.read (s.reg 12#5 + 8#64) .double, .read (s.reg 12#5 + 16#64) .double] := by
  simp (config := {decide := true}) [loadLeftRegister, loadRightRegister, dataEvents, Crypto.X25519.Add.RISCV64.scalar, Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

private theorem fieldMulArguments {s : CPU} (entryData : FieldMulBytes s) (a : Access)
    (observed : a ∈ dataEvents entry s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let allocated := execute [allocate] s
  let loaded := execute loadPrefix allocated
  have raw : entry = [allocate] ++ loadPrefix ++ [loadLeftRegister, loadRightRegister] ++ clearRegisters := rfl
  have none (u : CPU) : dataEvents [allocate] u = [] ∧ dataEvents clearRegisters u = [] := by constructor <;> rfl
  simp only [raw, dataEvents_append, List.mem_append, (none _).1, (none _).2, List.not_mem_nil, false_or, or_false] at observed
  have shape := mulPrefixMemory s
  rcases observed with pre | tail
  · have windows : loadPrefix.all (fun op => fitsWindow inputWindows op && keepsWindows inputWindows op) = true :=
      by decide +kernel
    have ram : ∀ w ∈ inputWindows, RAMWindow (allocated.reg w.reg) w.bytes := by
      intro w member
      simp only [inputWindows, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · change RAMWindow (allocated.reg 11#5) 32
        rw [show allocated.reg 11#5 = _ from shape.2.1]
        exact entryData.leftRAM
      · change RAMWindow (allocated.reg 12#5) 32
        rw [show allocated.reg 12#5 = _ from shape.2.2.1]
        exact entryData.rightRAM
    have permissions : ∀ w ∈ inputWindows, w.permitted allocated := by
      intro w member
      simp only [inputWindows, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl
      · change (allocated.reg 11#5).toNat % 8 = 0 ∧ allocated.mem.canRead (allocated.reg 11#5) 32 = true
        rw [show allocated.reg 11#5 = _ from shape.2.1, show allocated.mem = _ from shape.1]
        exact entryData.left
      · change (allocated.reg 12#5).toNat % 8 = 0 ∧ allocated.mem.canRead (allocated.reg 12#5) 32 = true
        rw [show allocated.reg 12#5 = _ from shape.2.2.1, show allocated.mem = _ from shape.1]
        exact entryData.right
    have access := dataPermissionsOfWindows allocated loadPrefix inputWindows windows permissions a pre
    rw [show allocated.mem = _ from shape.1] at access
    exact ⟨access, dataRAMOfWindows allocated loadPrefix inputWindows windows ram a pre⟩
  · have link : execute ([allocate] ++ loadPrefix) s = loaded := by rw [execute_append]
    rw [link, mulTailInputs, show loaded.reg 12#5 = _ from shape.2.2.2.2] at tail
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at tail
    have right (off : Nat) (align : off % 8 = 0) (fit : off + 8 ≤ 32) :
        (Access.read (s.reg 12#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true ∧
          RAMWindow (s.reg 12#5 + BitVec.ofNat 64 off) 8 := by
      have within : Crypto.RISCV64.InRegion (s.reg 12#5) 32
          (s.reg 12#5 + BitVec.ofNat 64 off) .double := ⟨off, fit, align, rfl⟩
      exact ⟨within.permitted_read entryData.right.1 entryData.right.2,
        entryData.rightRAM.offset (k := off) (size := 8) fit (by decide)⟩
    rcases tail with rfl | rfl
    · exact right 8 (by decide) (by decide)
    · exact right 16 (by decide) (by decide)

private theorem fieldMulBody {s : CPU} (entryData : FieldMulBytes s) (a : Access)
    (observed : a ∈ dataEvents body (execute entry s)) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let prepared := execute entry s
  have shape : EntryResult s prepared := entry_effect s
  have windows : body.all (fun op => fitsWindow bodyWindows op && keepsWindows bodyWindows op) = true :=
    by decide +kernel
  have permissions : ∀ w ∈ bodyWindows, w.permitted prepared := by
    intro w member
    simp only [bodyWindows, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    · change (prepared.reg 2#5).toNat % 8 = 0 ∧ prepared.mem.canRead (prepared.reg 2#5) 64 = true
      rw [show prepared.reg 2#5 = _ from shape.stack, shape.memory]
      exact ⟨entryData.scratchAligned, entryData.scratchRead⟩
    · change (prepared.reg 2#5).toNat % 8 = 0 ∧ prepared.mem.canWrite (prepared.reg 2#5) 64 = true
      rw [show prepared.reg 2#5 = _ from shape.stack, shape.memory]
      exact ⟨entryData.scratchAligned, entryData.scratchWrite⟩
    · change (prepared.reg 10#5).toNat % 8 = 0 ∧ prepared.mem.canWrite (prepared.reg 10#5) 32 = true
      rw [show prepared.reg 10#5 = _ from shape.target, shape.memory]
      exact entryData.out
  have ram : ∀ w ∈ bodyWindows, RAMWindow (prepared.reg w.reg) w.bytes := by
    intro w member
    simp only [bodyWindows, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    · change RAMWindow (prepared.reg 2#5) 64
      rw [show prepared.reg 2#5 = _ from shape.stack]
      exact entryData.scratchRAM
    · change RAMWindow (prepared.reg 2#5) 64
      rw [show prepared.reg 2#5 = _ from shape.stack]
      exact entryData.scratchRAM
    · change RAMWindow (prepared.reg 10#5) 32
      rw [show prepared.reg 10#5 = _ from shape.target]
      exact entryData.outRAM
  have access := dataPermissionsOfWindows prepared body bodyWindows windows permissions a observed
  rw [shape.memory] at access
  exact ⟨access, dataRAMOfWindows prepared body bodyWindows windows ram a observed⟩

private theorem fieldMulData {s : CPU} (entryData : FieldMulBytes s) (a : Access)
    (observed : a ∈ dataEvents leaf.program s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  have decomposition : leaf.program = entry ++ body ++ exit := by
    simp only [FieldOperation.program, program, body, List.append_assoc]
  have lastEmpty (u : CPU) : dataEvents exit u = [] := rfl
  simp only [decomposition, dataEvents_append, List.mem_append, lastEmpty, List.not_mem_nil, or_false] at observed
  exact observed.elim (fieldMulArguments entryData a) (fieldMulBody entryData a)

set_option maxRecDepth 16384 in
theorem fieldMul_fromMemory {s : CPU} {extent : Nat} (entryData : FieldMulBytes s)
    (text : CallerText leaf.image s.pc extent s) (even : s.pc.toNat % 2 = 0)
    (fits : Crypto.Keccak256.byteLength leaf.image + 2 ≤ extent) :
    SegmentAccess leaf.image leaf.program s (execute leaf.program s) :=
  segmentFromLoadedText s.pc [] leaf.image [] leaf.program
    (by simp [Crypto.Keccak256.byteLength]) even (by simpa only [List.nil_append, List.append_nil] using text.loaded)
    extent text.ram text.exec (by simpa only [Crypto.Keccak256.byteLength, List.flatMap_nil, List.length_nil, Nat.zero_add] using fits) (by unfold ChunkPacked; decide +kernel)
    (fun a data => (fieldMulData entryData a data).1)
    (fun a data => (fieldMulData entryData a data).2)

end Crypto.Ed25519.PublicKey.RISCV64
