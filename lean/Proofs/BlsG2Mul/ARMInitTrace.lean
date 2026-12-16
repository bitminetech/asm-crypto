import Proofs.BlsG1Mul.ARMInitTrace
import Proofs.BlsG2Mul.ARMInitStep

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsG1Mul.ARM64 (one_public one_frame zero_pairs_public)

private def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)

theorem zero_public {s t : State} (off : BitVec 12) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : ∀ i : Fin 18, s.mem.canWrite (s.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (gt : ∀ i : Fin 18, t.mem.canWrite (t.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (zeroCode off) s = decodedEvents (zeroCode off) t := by
  let setup : Instr := .addSubImm .W64 .ADD .x12 .sp off false
  let a := runDecoded [setup] s
  let b := runDecoded [setup] t
  have facts (u : State) :
      (runDecoded [setup] u).pc = u.pc+4#64 ∧ (runDecoded [setup] u).sp = u.sp ∧
      (runDecoded [setup] u).readReg64 .x12 = u.sp + off.zeroExtend 64 ∧
      (runDecoded [setup] u).mem = u.mem := by
    simp (config := {decide := true}) [setup,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      Crypto.ARM64.Imported.addWithCarry64_add]
  have fa := facts s; have fb := facts t
  have p : a.pc = b.pc := fa.1.trans ((congrArg (·+4#64) pc).trans fb.1.symm)
  have sp : a.sp = b.sp := fa.2.1.trans (stack.trans fb.2.1.symm)
  have ptr : a.readReg64 .x12 = b.readReg64 .x12 := fa.2.2.1.trans ((congrArg (·+off.zeroExtend 64) stack).trans fb.2.2.1.symm)
  have ws : ∀ i < 2 * 9, a.mem.canWrite (a.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi; rw [fa.2.2.2,fa.2.2.1]; exact gs ⟨i,by omega⟩
  have wt : ∀ i < 2 * 9, b.mem.canWrite (b.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi; rw [fb.2.2.2,fb.2.2.1]; exact gt ⟨i,by omega⟩
  have tail := zero_pairs_public 9 p sp ptr ws wt
  have front : decodedEvents [setup] s = decodedEvents [setup] t := by
    simp (config := {decide := true}) [setup,decodedEvents,instructionObservation,dataAccesses,
      runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.readReg,
      Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,pc,stack,Crypto.ARM64.Imported.addWithCarry64_add]
  change decodedEvents ([setup] ++ List.replicate 9 zeroPair) s = decodedEvents ([setup] ++ List.replicate 9 zeroPair) t
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, Crypto.HMACSHA256.ARM64.decodedEvents_append, front]
  exact congrArg (fun tr => decodedEvents [setup] t ++ tr) tail


theorem InitSite.events_public (k : InitSite) {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (a : k.Grants s) (b : k.Grants t) : decodedEvents k.code s = decodedEvents k.code t := by
  have x := one_frame s _ _ a.first
  have y := one_frame t _ _ b.first
  have p : (k.realX s).pc = (k.realX t).pc := x.2.2.trans ((congrArg (·+36#64) pc).trans y.2.2.symm)
  have st : (k.realX s).sp = (k.realX t).sp := x.1.trans (stack.trans y.1.symm)
  have i := BlsG1Mul.ARM64.zero_output (k.realX s) (k.dst+48) a.imag
  have j := BlsG1Mul.ARM64.zero_output (k.realX t) (k.dst+48) b.imag
  have p' : (k.initX s).pc = (k.initX t).pc := i.pc.trans ((congrArg (·+16#64) p).trans j.pc.symm)
  have st' : (k.initX s).sp = (k.initX t).sp := i.stack.trans (st.trans j.stack.symm)
  have u := one_frame (k.initX s) _ _ a.second
  have v := one_frame (k.initX t) _ _ b.second
  have p'' : (k.realY s).pc = (k.realY t).pc := u.2.2.trans ((congrArg (·+36#64) p').trans v.2.2.symm)
  have st'' : (k.realY s).sp = (k.realY t).sp := u.1.trans (st'.trans v.1.symm)
  have first := one_public _ _ pc stack a.first b.first
  have imag := BlsG1Mul.ARM64.zero_public (k.dst+48) p st a.imag b.imag
  have second := one_public _ _ p' st' a.second b.second
  have zeros := zero_public (k.dst+144) p'' st'' a.zeros b.zeros
  simp only [code,decodedEvents_append,Crypto.Poly1305.ARM64.run_append]
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) first imag) second) zeros

#print axioms InitSite.events_public
end Crypto.BlsG2Mul.ARM64
