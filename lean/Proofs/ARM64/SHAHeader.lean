import Proofs.ARM64.SHAPreparedCall

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (addWithCarry64_add addWithCarry64_sub nonvolatile)

private def frame : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 128 false
private def offsetLoad : Arm64.Instr := .ldr .W64 .X64 false .x5 (.Offset .x0 8)
private def countLoad : Arm64.Instr := .ldr .W64 .X64 false .x15 (.Offset .x0 16)
private def derivePointer : Arm64.Instr := .addSubShift .W64 .ADD .x2 .x0 .x5 .LSL 0

def stackBuffer (s : Arm64.State) : BitVec 64 := s.sp - 128
def payloadAddress (s : Arm64.State) : BitVec 64 := s.readReg64 .x0 + s.mem.read64 (s.readReg64 .x0 + 8)

structure HeaderReady (base : BitVec 64) (s out : Arm64.State) : Prop where
  pc : out.pc = base + 0x10
  live : out.status = s.status
  stack : out.sp = stackBuffer s
  mem : out.mem = s.mem
  payload : out.readReg64 .x2 = payloadAddress s
  count : out.readReg64 .x15 = s.mem.read64 (s.readReg64 .x0 + 16)
  dst : out.readReg64 .x1 = s.readReg64 .x1
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 550000 in
theorem header_loaded (base : BitVec 64) (s : Arm64.State) (code : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (pc : s.pc = base)
    (off : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true) (len : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true) :
    ∃ out, ObservedExecution base s out ∧ HeaderReady base s out := by
  let a := (s.writeReg64 .sp (stackBuffer s)).advancePC
  let b := (a.writeReg64 .x5 (s.mem.read64 (s.readReg64 .x0 + 8))).advancePC
  let c := (b.writeReg64 .x15 (s.mem.read64 (s.readReg64 .x0 + 16))).advancePC
  let d := (c.writeReg64 .x2 (payloadAddress s)).advancePC
  have f := loaded_instruction base s ⟨0, by decide⟩ frame code live (by simpa using pc) (by decide +kernel)
  have fEval : (program base).evalInst frame s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls frame s = _
    have arith := addWithCarry64_sub s.sp 128
    simp [a, frame, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, stackBuffer]
    exact congrArg (fun sp => (s.writeReg64 .sp sp).advancePC) arith
  rw [fEval] at f
  have ap : a.pc = base + 4#64 := by change s.pc + 4 = _; rw [pc]; rfl
  have l1 := loaded_instruction base a ⟨1, by decide⟩ offsetLoad code live ap (by decide +kernel)
  have l1Eval : (program base).evalInst offsetLoad a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls offsetLoad a = _
    have ah : a.mem.canRead (a.readReg64 .x0 + 8#64) 8 = true := off
    simp [b, offsetLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, ah, BitVec.truncate_eq_setWidth]
    rfl
  rw [l1Eval] at l1
  have bp : b.pc = base + 8#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have l2 := loaded_instruction base b ⟨2, by decide⟩ countLoad code live bp (by decide +kernel)
  have l2Eval : (program base).evalInst countLoad b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls countLoad b = _
    have bh : b.mem.canRead (b.readReg64 .x0 + 16#64) 8 = true := len
    simp [c, countLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, bh, BitVec.truncate_eq_setWidth]
    rfl
  rw [l2Eval] at l2
  have cp : c.pc = base + 12#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have p := loaded_instruction base c ⟨3, by decide⟩ derivePointer code live cp (by decide +kernel)
  have pEval : (program base).evalInst derivePointer c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls derivePointer c = _
    simp [d, derivePointer, payloadAddress, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  rw [pEval] at p
  refine ⟨d, chain f (chain l1 (chain l2 p)), ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (fun _ _ _ => rfl), rfl, ?_⟩⟩
  · change c.pc + 4 = _
    simp [cp, BitVec.add_assoc]
  · have unchanged (st : Arm64.State) : nonvolatile (st.writeReg64 .sp (stackBuffer s)) = nonvolatile st := rfl
    exact (Crypto.ARM64.Imported.nv_write_gpr c 2#5 (payloadAddress s) (by decide)).trans
      ((Crypto.ARM64.Imported.nv_write_gpr b 15#5 (s.mem.read64 (s.readReg64 .x0 + 16)) (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr a 5#5 (s.mem.read64 (s.readReg64 .x0 + 8)) (by decide)).trans (unchanged s)))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem header_paired {base : BitVec 64} {s t : Arm64.State}
    (code : (program base).CodeLoaded s.mem) (code' : (program base).CodeLoaded t.mem)
    (live : s.status = .Running) (live' : t.status = .Running) (pc : s.pc = base) (pc' : t.pc = base)
    (off : s.mem.canRead (s.readReg64 .x0 + 8) 8 = true) (off' : t.mem.canRead (t.readReg64 .x0 + 8) 8 = true)
    (len : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true) (len' : t.mem.canRead (t.readReg64 .x0 + 16) 8 = true)
    (sp : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0) :
    ∃ out other, PairedExecution base s t out other ∧ HeaderReady base s out ∧ HeaderReady base t other := by
  let a := (s.writeReg64 .sp (stackBuffer s)).advancePC
  let b := (a.writeReg64 .x5 (s.mem.read64 (s.readReg64 .x0 + 8))).advancePC
  let c := (b.writeReg64 .x15 (s.mem.read64 (s.readReg64 .x0 + 16))).advancePC
  let d := (c.writeReg64 .x2 (payloadAddress s)).advancePC
  let a' := (t.writeReg64 .sp (stackBuffer t)).advancePC
  let b' := (a'.writeReg64 .x5 (t.mem.read64 (t.readReg64 .x0 + 8))).advancePC
  let c' := (b'.writeReg64 .x15 (t.mem.read64 (t.readReg64 .x0 + 16))).advancePC
  let d' := (c'.writeReg64 .x2 (payloadAddress t)).advancePC
  have stack : stackBuffer s = stackBuffer t := by rw [stackBuffer,stackBuffer,sp]
  have fEval : (program base).evalInst frame s = a := by
    change Arm64.execInstWithSvc Arm64.noSyscalls frame s = _
    have arith := addWithCarry64_sub s.sp 128
    simp [a, frame, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, stackBuffer]
    exact congrArg (fun sp => (s.writeReg64 .sp sp).advancePC) arith
  have fEval' : (program base).evalInst frame t = a' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls frame t = _
    have arith := addWithCarry64_sub t.sp 128
    simp [a', frame, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, stackBuffer]
    exact congrArg (fun sp => (t.writeReg64 .sp sp).advancePC) arith
  have ap : a.pc = base + 4#64 := by change s.pc + 4 = _; rw [pc]; rfl
  have ap' : a'.pc = base + 4#64 := by change t.pc + 4 = _; rw [pc']; rfl
  have p1 := loaded_instruction_paired (base := base) (i := frame) ⟨0,by decide⟩
    (show (program base).CodeLoaded s.mem from code) (show (program base).CodeLoaded t.mem from code')
    (show s.status = .Running from live) (show t.status = .Running from live') (by simpa using pc) (by simpa using pc')
    (by decide +kernel) rfl (show s.sp = t.sp from sp)
    (by rw [fEval,fEval']; exact ap.trans ap'.symm) (by rw [fEval,fEval']; exact stack) rfl
  rw [fEval,fEval'] at p1
  have l1Eval : (program base).evalInst offsetLoad a = b := by
    change Arm64.execInstWithSvc Arm64.noSyscalls offsetLoad a = _
    have ah : a.mem.canRead (a.readReg64 .x0 + 8#64) 8 = true := off
    simp [b, offsetLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, ah, BitVec.truncate_eq_setWidth]
    rfl
  have l1Eval' : (program base).evalInst offsetLoad a' = b' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls offsetLoad a' = _
    have ah : a'.mem.canRead (a'.readReg64 .x0 + 8#64) 8 = true := off'
    simp [b', offsetLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, ah, BitVec.truncate_eq_setWidth]
    rfl
  have bp : b.pc = base + 8#64 := by change a.pc + 4 = _; simp [ap, BitVec.add_assoc]
  have bp' : b'.pc = base + 8#64 := by change a'.pc + 4 = _; simp [ap', BitVec.add_assoc]
  have p2 := loaded_instruction_paired (base := base) (i := offsetLoad) ⟨1,by decide⟩
    (show (program base).CodeLoaded a.mem from code) (show (program base).CodeLoaded a'.mem from code')
    (show a.status = .Running from live) (show a'.status = .Running from live') ap ap'
    (by decide +kernel) rfl (show a.sp = a'.sp from stack)
    (by rw [l1Eval,l1Eval']; exact bp.trans bp'.symm) (by rw [l1Eval,l1Eval']; exact stack) (by have h : a.readReg64 .x0 = a'.readReg64 .x0 := src; simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,offsetLoad,Arm64.evalAddrMode,h])
  rw [l1Eval,l1Eval'] at p2
  have l2Eval : (program base).evalInst countLoad b = c := by
    change Arm64.execInstWithSvc Arm64.noSyscalls countLoad b = _
    have bh : b.mem.canRead (b.readReg64 .x0 + 16#64) 8 = true := len
    simp [c, countLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, bh, BitVec.truncate_eq_setWidth]
    rfl
  have l2Eval' : (program base).evalInst countLoad b' = c' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls countLoad b' = _
    have bh : b'.mem.canRead (b'.readReg64 .x0 + 16#64) 8 = true := len'
    simp [c', countLoad, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, bh, BitVec.truncate_eq_setWidth]
    rfl
  have cp : c.pc = base + 12#64 := by change b.pc + 4 = _; simp [bp, BitVec.add_assoc]
  have cp' : c'.pc = base + 12#64 := by change b'.pc + 4 = _; simp [bp', BitVec.add_assoc]
  have p3 := loaded_instruction_paired (base := base) (i := countLoad) ⟨2,by decide⟩
    (show (program base).CodeLoaded b.mem from code) (show (program base).CodeLoaded b'.mem from code')
    (show b.status = .Running from live) (show b'.status = .Running from live') bp bp'
    (by decide +kernel) rfl (show b.sp = b'.sp from stack)
    (by rw [l2Eval,l2Eval']; exact cp.trans cp'.symm) (by rw [l2Eval,l2Eval']; exact stack) (by have h : b.readReg64 .x0 = b'.readReg64 .x0 := src; simp only [dataAccesses,Crypto.ARM64.Imported.dataAccesses,countLoad,Arm64.evalAddrMode,h])
  rw [l2Eval,l2Eval'] at p3
  have pEval : (program base).evalInst derivePointer c = d := by
    change Arm64.execInstWithSvc Arm64.noSyscalls derivePointer c = _
    simp [d, derivePointer, payloadAddress, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  have pEval' : (program base).evalInst derivePointer c' = d' := by
    change Arm64.execInstWithSvc Arm64.noSyscalls derivePointer c' = _
    simp [d', derivePointer, payloadAddress, Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, addWithCarry64_add]
    rfl
  have p4 := loaded_instruction_paired (base := base) (i := derivePointer) ⟨3,by decide⟩
    (show (program base).CodeLoaded c.mem from code) (show (program base).CodeLoaded c'.mem from code')
    (show c.status = .Running from live) (show c'.status = .Running from live') cp cp'
    (by decide +kernel) rfl (show c.sp = c'.sp from stack)
    (by rw [pEval,pEval']; change c.pc + 4 = c'.pc + 4; rw [cp,cp']) (by rw [pEval,pEval']; exact stack) rfl
  rw [pEval,pEval'] at p4
  have ready {u : Arm64.State} (pos : u.pc = base) :
      let aa := (u.writeReg64 .sp (stackBuffer u)).advancePC
      let bb := (aa.writeReg64 .x5 (u.mem.read64 (u.readReg64 .x0 + 8))).advancePC
      let cc := (bb.writeReg64 .x15 (u.mem.read64 (u.readReg64 .x0 + 16))).advancePC
      HeaderReady base u ((cc.writeReg64 .x2 (payloadAddress u)).advancePC) := by
    dsimp only
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,(fun _ _ _ => rfl),rfl,?_⟩
    · change u.pc + 4 + 4 + 4 + 4 = _
      simp [pos,BitVec.add_assoc]
    · exact (Crypto.ARM64.Imported.nv_write_gpr _ 2#5 _ (by decide)).trans
        ((Crypto.ARM64.Imported.nv_write_gpr _ 15#5 _ (by decide)).trans
          ((Crypto.ARM64.Imported.nv_write_gpr _ 5#5 _ (by decide)).trans rfl))
  exact ⟨_,_,p1.append (p2.append (p3.append p4)),ready pc,ready pc'⟩

end Crypto.ARM64.SHA
