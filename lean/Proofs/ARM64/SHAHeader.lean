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
    ∃ out, Arm64.Steps (program base) s out ∧ HeaderReady base s out := by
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

end Crypto.ARM64.SHA
