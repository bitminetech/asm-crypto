import Proofs.ARM64.SHAPreparedLoop

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (region_store_delta write64_cells_outside addWithCarry64_add)

private def reverseWords (r : BitVec 5) : Arm64.Instr := .simdTwoRegMisc true true 0 0 r r
private def storeDigest : Arm64.Instr := .simdLdSt1Multi false true 0 2 .x1 false 0 0
private def zeroStatus : Arm64.Instr := .moveWide .W64 .MOVZ .x0 0 0
private def restoreStack : Arm64.Instr := .addSubImm .W64 .ADD .sp .sp 128 false
private def returnInstr : Arm64.Instr := .ret .x30

def digestMemory (s : Arm64.State) : Arm64.Memory :=
  let dst := s.readReg64 .x1
  let first := swapBlockLanes (s.readVReg128 0)
  let second := swapBlockLanes (s.readVReg128 1)
  (s.mem.write128 dst first).write128 (dst + 16#64) second

theorem digest_memory_frame (s : Arm64.State) (p : BitVec 64)
    (outside : 32 ≤ (p - s.readReg64 .x1).toNat) :
    (digestMemory s).cells p = s.mem.cells p := by
  unfold digestMemory Arm64.Memory.write128
  have delta (i : Nat) (h : i + 8 ≤ 32) :
      8 ≤ (p - (s.readReg64 .x1 + BitVec.ofNat 64 i)).toNat :=
    region_store_delta _ _ i 32 8 h outside
  have h0 : 8 ≤ (p - s.readReg64 .x1).toNat := by omega
  have h8 : 8 ≤ (p - (s.readReg64 .x1 + 8#64)).toNat := delta 8 (by decide)
  have h16 : 8 ≤ (p - (s.readReg64 .x1 + 16#64)).toNat := delta 16 (by decide)
  have h24 : 8 ≤ (p - (s.readReg64 .x1 + 16#64 + 8#64)).toNat := by
    rw [BitVec.add_assoc]
    exact delta 24 (by decide)
  rw [write64_cells_outside _ _ _ _ h24, write64_cells_outside _ _ _ _ h16,
    write64_cells_outside _ _ _ _ h8, write64_cells_outside _ _ _ _ h0]

private theorem loaded_after_store (base : BitVec 64) (s : Arm64.State)
    (loaded : (program base).CodeLoaded s.mem)
    (outside : ∀ j, j < (program base).code.length →
      32 ≤ (base + BitVec.ofNat 64 j - s.readReg64 .x1).toNat) :
    (program base).CodeLoaded (digestMemory s) := by
  obtain ⟨aligned, fits, code⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp loaded
  apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
  refine ⟨aligned, fits, ?_⟩
  intro i hi
  have eq : (digestMemory s).cells ((program base).base + BitVec.ofNat 64 i) =
      s.mem.cells ((program base).base + BitVec.ofNat 64 i) := digest_memory_frame s _ (outside i hi)
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, eq] using code i hi

private theorem restore_eval (base : BitVec 64) (s : Arm64.State) :
    (program base).evalInst restoreStack s = (s.writeReg64 .sp (s.sp + 128)).advancePC := by
  change Arm64.execInstWithSvc Arm64.noSyscalls restoreStack s = _
  simp [restoreStack, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]

structure DigestResult (s out : Arm64.State) : Prop where
  pc : out.pc = s.readReg64 .x30
  live : out.status = .Running
  stack : out.sp = s.sp + 128
  status : out.readReg64 .x0 = 0
  mem : out.mem = digestMemory s
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  nonvolatile : Crypto.ARM64.Imported.nonvolatile out = Crypto.ARM64.Imported.nonvolatile s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem return_loaded (base : BitVec 64) (s : Arm64.State)
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (pc : s.pc = base + 0x27c)
    (output : s.mem.canWrite (s.readReg64 .x1) 32 = true) (aligned : s.sp.toNat % 16 = 0)
    (outside : ∀ j, j < (program base).code.length →
      32 ≤ (base + BitVec.ofNat 64 j - s.readReg64 .x1).toNat) :
    ∃ out, ObservedExecution base s out true ∧ DigestResult s out := by
  let a := (s.writeVReg128 0 (swapBlockLanes (s.readVReg128 0))).advancePC
  let b := (a.writeVReg128 1 (swapBlockLanes (s.readVReg128 1))).advancePC
  let c := (b.setMem (digestMemory s)).advancePC
  let d := (c.writeReg64 .x0 0).advancePC
  let e := (d.writeReg64 .sp (s.sp + 128)).advancePC
  have r1 := loaded_instruction base s ⟨159, by decide⟩ (reverseWords 0) loaded live pc (by decide +kernel)
  rw [show (program base).evalInst (reverseWords 0) s = a from step_rev32 s 0] at r1
  have ap : a.pc = base + 0x280 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have r2 := loaded_instruction base a ⟨160, by decide⟩ (reverseWords 1) loaded live ap (by decide +kernel)
  have retain : a.readVReg128 1 = s.readVReg128 1 := by simp [a, Arm64.State.readVReg128, Arm64.State.writeVReg128,
    Arm64.State.advancePC, Arm64.VRegFile.read, Arm64.VRegFile.write]
  have evalRev : (program base).evalInst (reverseWords 1) a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls (reverseWords 1) a = _
    rw [reverseWords, step_rev32, retain]
  rw [evalRev] at r2
  have bp : b.pc = base + 0x284 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have r3 := loaded_instruction base b ⟨161, by decide⟩ storeDigest loaded live bp (by decide +kernel)
  have evalStore : (program base).evalInst storeDigest b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls storeDigest b = _
    have bytes : b.mem.canWrite (b.readReg64 .x1) 32 = true := output
    have reg0 : b.readVReg128 0#5 = swapBlockLanes (s.readVReg128 0) := by
      simp [a, b, Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.advancePC,
        Arm64.VRegFile.read, Arm64.VRegFile.write]
    have reg1 : b.readVReg128 (0#5 + 1#5) = swapBlockLanes (s.readVReg128 1) := by
      simp [b, Arm64.State.readVReg128, Arm64.State.writeVReg128,
        Arm64.State.advancePC, Arm64.VRegFile.read, Arm64.VRegFile.write]
    simp only [storeDigest, Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
      Arm64.SimdMemSize.bytes]
    change (if !b.mem.canWrite (b.readReg64 .x1) 32 then _ else _) = _
    rw [bytes]
    change (b.setMem (Arm64.simdStoreRegs .Q128 b.readVReg128 2 0 (b.readReg64 .x1) b.mem)).advancePC = _
    simp only [Arm64.simdStoreRegs, reg0, reg1, Arm64.Memory.writeSimdSized]
    rfl
  rw [evalStore] at r3
  have cp : c.pc = base + 0x288 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have codeAfter := loaded_after_store base s loaded outside
  have r4 := loaded_instruction base c ⟨162, by decide⟩ zeroStatus codeAfter live cp (by decide +kernel)
  have evalZero : (program base).evalInst zeroStatus c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroStatus c = _
    simp [zeroStatus, d, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  rw [evalZero] at r4
  have dp : d.pc = base + 0x28c := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have r5 := loaded_instruction base d ⟨163, by decide⟩ restoreStack codeAfter live dp (by decide +kernel)
  rw [show (program base).evalInst restoreStack d = e from restore_eval base d] at r5
  have ep : e.pc = base + 0x290 := by change d.pc + 4 = _; simp [dp, BitVec.add_assoc]
  have r6 := loaded_instruction base e ⟨164, by decide⟩ returnInstr codeAfter live ep (by decide +kernel)
  let out := e.setPC (s.readReg64 .x30)
  have evalRet : (program base).evalInst returnInstr e = out := by
    change e.setPC (e.readReg64 .x30) = out
    rfl
  rw [evalRet] at r6
  refine ⟨out, chain r1 (chain r2 (chain r3 (chain r4 (chain r5 r6)))),
    ⟨rfl, live, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩⟩
  · exact (keep_vectors_vwrite _ 1 _ (by decide)).trans (keep_vectors_vwrite _ 0 _ (by decide))
  · change Crypto.ARM64.Imported.nonvolatile (d.writeReg64 .sp (s.sp + 128)) =
    Crypto.ARM64.Imported.nonvolatile s
    have keepSp : Crypto.ARM64.Imported.nonvolatile (d.writeReg64 .sp (s.sp + 128)) =
        Crypto.ARM64.Imported.nonvolatile d := rfl
    rw [keepSp]
    exact Crypto.ARM64.Imported.nv_write_gpr c 0 0 (by decide)

end Crypto.ARM64.SHA
