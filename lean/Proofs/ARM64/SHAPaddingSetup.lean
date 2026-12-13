import Proofs.ARM64.SHAZeroPadding
import Proofs.ARM64.ImportedHeaderPadding

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (addWithCarry64_add remainder_mask ofNat_full_blocks ofNat_tail_offset nonvolatile)

private def maskCount : Arm64.Instr := .logicalImm .W64 .AND .x17 .x15 63
private def divide : Arm64.Instr := .bitfield .W64 .UBFM .x3 .x15 6 63
private def tailPointer : Arm64.Instr := .addSubShift .W64 .ADD .x5 .x2 .x3 .LSL 6
private def clearIndex : Arm64.Instr := .moveWide .W64 .MOVZ .x6 0 0

structure SetupReady (base : BitVec 64) (s out : Arm64.State) : Prop where
  pc : out.pc = base + 0x40
  live : out.status = s.status
  stack : out.sp = s.sp
  mem : out.mem = s.mem
  payload : out.readReg64 .x2 = s.readReg64 .x2
  count : out.readReg64 .x15 = s.readReg64 .x15
  blocks : out.readReg64 .x3 = s.readReg64 .x15 >>> 6
  tail : out.readReg64 .x5 = s.readReg64 .x2 + ((s.readReg64 .x15 >>> 6) <<< 6)
  rem : (out.readReg64 .x17).toNat = (s.readReg64 .x15).toNat % 64
  index : out.readReg64 .x6 = 0#64
  dst : out.readReg64 .x1 = s.readReg64 .x1
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
theorem setup_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 0x30) :
    ∃ out, ObservedExecution base s out ∧ SetupReady base s out := by
  let a := (s.writeReg64 .x17 (s.readReg64 .x15 &&& 63#64)).advancePC
  let b := (a.writeReg64 .x3 (s.readReg64 .x15 >>> 6)).advancePC
  let c := (b.writeReg64 .x5 (s.readReg64 .x2 + ((s.readReg64 .x15 >>> 6) <<< 6))).advancePC
  let d := (c.writeReg64 .x6 0).advancePC
  have f := loaded_instruction base s ⟨12, by decide⟩ maskCount code live pc (by decide +kernel)
  have fEval : (program base).evalInst maskCount s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls maskCount s = _
    simp [maskCount, a, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.writeReg]
  rw [fEval] at f
  have ap : a.pc = base + 0x34#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have l1 := loaded_instruction base a ⟨13, by decide⟩ divide code live ap (by decide +kernel)
  have l1Eval : (program base).evalInst divide a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls divide a = _
    simp [a, b, divide, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  rw [l1Eval] at l1
  have bp : b.pc = base + 0x38#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have l2 := loaded_instruction base b ⟨14, by decide⟩ tailPointer code live bp (by decide +kernel)
  have l2Eval : (program base).evalInst tailPointer b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls tailPointer b = _
    simp [a, b, c, tailPointer, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  rw [l2Eval] at l2
  have cp : c.pc = base + 0x3c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have p := loaded_instruction base c ⟨15, by decide⟩ clearIndex code live cp (by decide +kernel)
  have pEval : (program base).evalInst clearIndex c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls clearIndex c = _
    simp [d, clearIndex, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  rw [pEval] at p
  refine ⟨d, chain f (chain l1 (chain l2 p)),
    ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, remainder_mask _, rfl, rfl, rfl, (fun _ _ _ => rfl), rfl, ?_⟩⟩
  · change c.pc + 4 = _
    simp [cp, BitVec.add_assoc]
  · exact (Crypto.ARM64.Imported.nv_write_gpr c 6#5 0 (by decide)).trans
      ((Crypto.ARM64.Imported.nv_write_gpr b 5#5 (s.readReg64 .x2 + ((s.readReg64 .x15 >>> 6) <<< 6)) (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr a 3#5 (s.readReg64 .x15 >>> 6) (by decide)).trans
          (Crypto.ARM64.Imported.nv_write_gpr s 17#5 (s.readReg64 .x15 &&& 63#64) (by decide))))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem setup_paired {base s t}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running)
    (pc : s.pc = base + 0x30) (pc' : t.pc = base + 0x30) (sp : s.sp = t.sp) :
    ∃ out other, PairedExecution base s t out other ∧ SetupReady base s out ∧ SetupReady base t other := by
  let a := (s.writeReg64 .x17 (s.readReg64 .x15 &&& 63#64)).advancePC
  let b := (a.writeReg64 .x3 (s.readReg64 .x15 >>> 6)).advancePC
  let c := (b.writeReg64 .x5 (s.readReg64 .x2 + ((s.readReg64 .x15 >>> 6) <<< 6))).advancePC
  let d := (c.writeReg64 .x6 0).advancePC
  let a' := (t.writeReg64 .x17 (t.readReg64 .x15 &&& 63#64)).advancePC
  let b' := (a'.writeReg64 .x3 (t.readReg64 .x15 >>> 6)).advancePC
  let c' := (b'.writeReg64 .x5 (t.readReg64 .x2 + ((t.readReg64 .x15 >>> 6) <<< 6))).advancePC
  let d' := (c'.writeReg64 .x6 0).advancePC
  have fEval : (program base).evalInst maskCount s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls maskCount s = _
    simp [maskCount, a, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.writeReg]
  have fEval' : (program base).evalInst maskCount t = a' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls maskCount t = _
    simp [maskCount, a', Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical,
      Arm64.State.readReg, Arm64.State.writeReg]
  have ap : a.pc = base + 0x34#64 := by change s.pc + 4 = _; simp [pc, BitVec.add_assoc]
  have ap' : a'.pc = base + 0x34#64 := by change t.pc + 4 = _; simp [pc', BitVec.add_assoc]
  have pair1 := loaded_instruction_paired (base := base) (i := maskCount) ⟨12,by decide⟩
    (show (program base).CodeLoaded s.mem from code) (show (program base).CodeLoaded t.mem from code')
    (show s.status = .Running from live) (show t.status = .Running from live') pc pc'
    (by decide +kernel) rfl sp
    (by rw [fEval,fEval']; exact ap.trans ap'.symm) (by rw [fEval,fEval']; exact sp) rfl
  rw [fEval,fEval'] at pair1
  have l1Eval : (program base).evalInst divide a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls divide a = _
    simp [a, b, divide, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have l1Eval' : (program base).evalInst divide a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls divide a' = _
    simp [a', b', divide, Arm64.execInstWithSvc, Arm64.execBitfield, Arm64.evalBitfield,
      Arm64.State.readReg, Arm64.State.writeReg]
    rfl
  have bp : b.pc = base + 0x38#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 0x38#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have pair2 := loaded_instruction_paired (base := base) (i := divide) ⟨13,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') ap ap'
    (by decide +kernel) rfl sp
    (by rw [l1Eval,l1Eval']; exact bp.trans bp'.symm) (by rw [l1Eval,l1Eval']; exact sp) rfl
  rw [l1Eval,l1Eval'] at pair2
  have l2Eval : (program base).evalInst tailPointer b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls tailPointer b = _
    simp [a, b, c, tailPointer, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  have l2Eval' : (program base).evalInst tailPointer b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls tailPointer b' = _
    simp [a', b', c', tailPointer, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
  have cp : c.pc = base + 0x3c#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have cp' : c'.pc = base + 0x3c#64 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
  have pair3 := loaded_instruction_paired (base := base) (i := tailPointer) ⟨14,by decide⟩
    (show (program base).CodeLoaded b.mem from code) (show (program base).CodeLoaded b'.mem from code')
    (show b.status = .Running from live) (show b'.status = .Running from live') bp bp'
    (by decide +kernel) rfl sp
    (by rw [l2Eval,l2Eval']; exact cp.trans cp'.symm) (by rw [l2Eval,l2Eval']; exact sp) rfl
  rw [l2Eval,l2Eval'] at pair3
  have pEval : (program base).evalInst clearIndex c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls clearIndex c = _
    simp [d, clearIndex, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  have pEval' : (program base).evalInst clearIndex c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls clearIndex c' = _
    simp [d', clearIndex, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg]
  have pair4 := loaded_instruction_paired (base := base) (i := clearIndex) ⟨15,by decide⟩
    (show (program base).CodeLoaded c.mem from code) (show (program base).CodeLoaded c'.mem from code')
    (show c.status = .Running from live) (show c'.status = .Running from live') cp cp'
    (by decide +kernel) rfl sp
    (by rw [pEval,pEval']; change c.pc + 4 = c'.pc + 4; rw [cp,cp']) (by rw [pEval,pEval']; exact sp) rfl
  rw [pEval,pEval'] at pair4

  have ready {s : Arm64.State} (pc : s.pc = base + 0x30) :
    let a := (s.writeReg64 .x17 (s.readReg64 .x15 &&& 63#64)).advancePC
    let b := (a.writeReg64 .x3 (s.readReg64 .x15 >>> 6)).advancePC
    let c := (b.writeReg64 .x5 (s.readReg64 .x2 + ((s.readReg64 .x15 >>> 6) <<< 6))).advancePC
    SetupReady base s ((c.writeReg64 .x6 0).advancePC) := by
    intro a b c
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,remainder_mask _,rfl,rfl,rfl,(fun _ _ _ => rfl),rfl,?_⟩
    · change s.pc + 4 + 4 + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · exact (Crypto.ARM64.Imported.nv_write_gpr c 6#5 0 (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr b 5#5 _ (by decide)).trans
          ((Crypto.ARM64.Imported.nv_write_gpr a 3#5 _ (by decide)).trans
            (Crypto.ARM64.Imported.nv_write_gpr s 17#5 _ (by decide))))
  exact ⟨_,_,pair1.append (pair2.append (pair3.append pair4)),ready pc,ready pc'⟩

end Crypto.ARM64.SHA
