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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem return_paired {base : BitVec 64} {s t : Arm64.State}
    (loaded : (program base).CodeLoaded s.mem) (loaded' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x27c) (pc' : t.pc = base + 0x27c)
    (output : s.mem.canWrite (s.readReg64 .x1) 32 = true)
    (output' : t.mem.canWrite (t.readReg64 .x1) 32 = true)
    (outside : ∀ j, j < (program base).code.length →
      32 ≤ (base + BitVec.ofNat 64 j - s.readReg64 .x1).toNat)
    (outside' : ∀ j, j < (program base).code.length →
      32 ≤ (base + BitVec.ofNat 64 j - t.readReg64 .x1).toNat)
    (sp : s.sp = t.sp) (dst : s.readReg64 .x1 = t.readReg64 .x1)
    (ret : s.readReg64 .x30 = t.readReg64 .x30) :
    ∃ out other, PairedExecution base s t out other true := by
  let a := (s.writeVReg128 0 (swapBlockLanes (s.readVReg128 0))).advancePC
  let b := (a.writeVReg128 1 (swapBlockLanes (s.readVReg128 1))).advancePC
  let c := (b.setMem (digestMemory s)).advancePC
  let d := (c.writeReg64 .x0 0).advancePC
  let e := (d.writeReg64 .sp (s.sp + 128)).advancePC
  let a' := (t.writeVReg128 0 (swapBlockLanes (t.readVReg128 0))).advancePC
  let b' := (a'.writeVReg128 1 (swapBlockLanes (t.readVReg128 1))).advancePC
  let c' := (b'.setMem (digestMemory t)).advancePC
  let d' := (c'.writeReg64 .x0 0).advancePC
  let e' := (d'.writeReg64 .sp (t.sp + 128)).advancePC
  have firstEval : (program base).evalInst (reverseWords 0) s = a := step_rev32 s 0
  have firstEval' : (program base).evalInst (reverseWords 0) t = a' := step_rev32 t 0
  have ap : a.pc = base + 0x280 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x280 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have p1 := loaded_instruction_paired (base := base) (i := (reverseWords 0)) ⟨159,by decide⟩
    (show (program base).CodeLoaded s.mem from loaded) (show (program base).CodeLoaded t.mem from loaded')
    (show s.status = .Running from live) (show t.status = .Running from live') pc pc'
    (by decide +kernel) rfl (show s.sp = t.sp from sp)
    (by rw [firstEval,firstEval']; exact ap.trans ap'.symm) (by rw [firstEval,firstEval']; exact sp) rfl
  rw [firstEval,firstEval'] at p1
  have retain : a.readVReg128 1 = s.readVReg128 1 := by simp [a, Arm64.State.readVReg128, Arm64.State.writeVReg128,
    Arm64.State.advancePC, Arm64.VRegFile.read, Arm64.VRegFile.write]
  have evalRev : (program base).evalInst (reverseWords 1) a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls (reverseWords 1) a = _
    rw [reverseWords, step_rev32, retain]
  have retain' : a'.readVReg128 1 = t.readVReg128 1 := by simp [a', Arm64.State.readVReg128, Arm64.State.writeVReg128,
    Arm64.State.advancePC, Arm64.VRegFile.read, Arm64.VRegFile.write]
  have evalRev' : (program base).evalInst (reverseWords 1) a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls (reverseWords 1) a' = _
    rw [reverseWords, step_rev32, retain']
  have bp : b.pc = base + 0x284 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x284 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have p2 := loaded_instruction_paired (base := base) (i := (reverseWords 1)) ⟨160,by decide⟩
    (show (program base).CodeLoaded a.mem from loaded) (show (program base).CodeLoaded a'.mem from loaded')
    (show a.status = .Running from live) (show a'.status = .Running from live') ap ap'
    (by decide +kernel) rfl (show a.sp = a'.sp from sp)
    (by rw [evalRev,evalRev']; exact bp.trans bp'.symm) (by rw [evalRev,evalRev']; exact sp) rfl
  rw [evalRev,evalRev'] at p2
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
  have evalStore' : (program base).evalInst storeDigest b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls storeDigest b' = _
    have bytes : b'.mem.canWrite (b'.readReg64 .x1) 32 = true := output'
    have reg0 : b'.readVReg128 0#5 = swapBlockLanes (t.readVReg128 0) := by
      simp [a', b', Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.State.advancePC,
        Arm64.VRegFile.read, Arm64.VRegFile.write]
    have reg1 : b'.readVReg128 (0#5 + 1#5) = swapBlockLanes (t.readVReg128 1) := by
      simp [b', Arm64.State.readVReg128, Arm64.State.writeVReg128,
        Arm64.State.advancePC, Arm64.VRegFile.read, Arm64.VRegFile.write]
    simp only [storeDigest, Arm64.execInstWithSvc, Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ,
      Arm64.SimdMemSize.bytes]
    change (if !b'.mem.canWrite (b'.readReg64 .x1) 32 then _ else _) = _
    rw [bytes]
    change (b'.setMem (Arm64.simdStoreRegs .Q128 b'.readVReg128 2 0 (b'.readReg64 .x1) b'.mem)).advancePC = _
    simp only [Arm64.simdStoreRegs, reg0, reg1, Arm64.Memory.writeSimdSized]
    rfl
  have cp : c.pc = base + 0x288 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have cp' : c'.pc = base + 0x288 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
  have p3 := loaded_instruction_paired (base := base) (i := storeDigest) ⟨161,by decide⟩
    (show (program base).CodeLoaded b.mem from loaded) (show (program base).CodeLoaded b'.mem from loaded')
    (show b.status = .Running from live) (show b'.status = .Running from live') bp bp'
    (by decide +kernel) rfl (show b.sp = b'.sp from sp)
    (by rw [evalStore,evalStore']; exact cp.trans cp'.symm) (by rw [evalStore,evalStore']; exact sp) (by change [Crypto.ARM64.Imported.DataAccess.mk true (s.readReg64 .x1) 32] = _; change _ = [Crypto.ARM64.Imported.DataAccess.mk true (t.readReg64 .x1) 32]; rw [dst])
  rw [evalStore,evalStore'] at p3
  have evalZero : (program base).evalInst zeroStatus c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroStatus c = _
    simp [zeroStatus, d, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  have evalZero' : (program base).evalInst zeroStatus c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls zeroStatus c' = _
    simp [zeroStatus, d', Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  have dp : d.pc = base + 0x28c := by change c.pc + 4 = _; simp [cp, BitVec.add_assoc]
  have dp' : d'.pc = base + 0x28c := by change c'.pc + 4 = _; simp [cp', BitVec.add_assoc]
  have codeAfter := loaded_after_store base s loaded outside
  have codeAfter' := loaded_after_store base t loaded' outside'
  have p4 := loaded_instruction_paired (base := base) (i := zeroStatus) ⟨162,by decide⟩
    (show (program base).CodeLoaded c.mem from codeAfter) (show (program base).CodeLoaded c'.mem from codeAfter')
    (show c.status = .Running from live) (show c'.status = .Running from live') cp cp'
    (by decide +kernel) rfl (show c.sp = c'.sp from sp)
    (by rw [evalZero,evalZero']; exact dp.trans dp'.symm) (by rw [evalZero,evalZero']; exact sp) rfl
  rw [evalZero,evalZero'] at p4
  have restoreEq : (program base).evalInst restoreStack d = e := restore_eval base d
  have restoreEq' : (program base).evalInst restoreStack d' = e' := restore_eval base d'
  have ep : e.pc = base + 0x290 := by change d.pc + 4 = _; simp [dp, BitVec.add_assoc]
  have ep' : e'.pc = base + 0x290 := by change d'.pc + 4 = _; simp [dp', BitVec.add_assoc]
  have p5 := loaded_instruction_paired (base := base) (i := restoreStack) ⟨163,by decide⟩
    (show (program base).CodeLoaded d.mem from codeAfter) (show (program base).CodeLoaded d'.mem from codeAfter')
    (show d.status = .Running from live) (show d'.status = .Running from live') dp dp'
    (by decide +kernel) rfl (show d.sp = d'.sp from sp)
    (by rw [restoreEq,restoreEq']; exact ep.trans ep'.symm) (by rw [restoreEq,restoreEq']; change s.sp + 128 = t.sp + 128; rw [sp]) rfl
  rw [restoreEq,restoreEq'] at p5
  let out := e.setPC (s.readReg64 .x30)
  have evalRet : (program base).evalInst returnInstr e = out := by
    change e.setPC (e.readReg64 .x30) = out
    rfl
  let out' := e'.setPC (t.readReg64 .x30)
  have evalRet' : (program base).evalInst returnInstr e' = out' := by
    change e'.setPC (e'.readReg64 .x30) = out'
    rfl
  have p6 := loaded_instruction_paired (base := base) (i := returnInstr) ⟨164,by decide⟩
    (show (program base).CodeLoaded e.mem from codeAfter) (show (program base).CodeLoaded e'.mem from codeAfter')
    (show e.status = .Running from live) (show e'.status = .Running from live') ep ep'
    (by decide +kernel) rfl (show e.sp = e'.sp from by change s.sp + 128 = t.sp + 128; rw [sp])
    (by rw [evalRet,evalRet']; exact ret) (by rw [evalRet,evalRet']; change s.sp + 128 = t.sp + 128; rw [sp]) rfl
  rw [evalRet,evalRet'] at p6
  exact ⟨_,_,p1.append (p2.append (p3.append (p4.append (p5.append p6))))⟩

end Crypto.ARM64.SHA
