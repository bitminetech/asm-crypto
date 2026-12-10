import Proofs.BlsG1Mul.ARMInfinityInit
import Proofs.P256ModPow.ARMPublicFlow

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Neg.ARM64 (copyPair copyPairState WordGrants)

theorem copy_pair_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (src : s.readReg64 .x11 = t.readReg64 .x11) (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (gs : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 2)
    (gt : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) 2) :
    decodedEvents copyPair s = decodedEvents copyPair t := by
  have s0 := gs 0 (by decide); have s1 := gs 1 (by decide)
  have t0 := gt 0 (by decide); have t1 := gt 1 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul, BitVec.add_zero] at s0 s1 t0 t1
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, beq_iff_eq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at s0 s1 t0 t1 src dst
  rw [src, dst] at s0 s1
  simp (config := {decide := true}) [copyPair, decodedEvents, instructionObservation, dataAccesses,
    runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.writeSized, s0.1, s1.1, s0.2, s1.2, t0.1, t1.1, t0.2, t1.2,
    pc, stack, src, dst, BitVec.add_assoc]


theorem copy_pairs_public (n : Nat) {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (src : s.readReg64 .x11 = t.readReg64 .x11) (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (gs : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) (2 * n))
    (gt : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) (2 * n)) :
    decodedEvents (Crypto.BlsG1Neg.ARM64.pairCode n) s = decodedEvents (Crypto.BlsG1Neg.ARM64.pairCode n) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have firstS : WordGrants s.mem (s.readReg64 .x11) (s.readReg64 .x12) 2 := by
      intro i hi; exact gs i (by omega)
    have firstT : WordGrants t.mem (t.readReg64 .x11) (t.readReg64 .x12) 2 := by
      intro i hi; exact gt i (by omega)
    have trace := copy_pair_public pc stack src dst firstS firstT
    have a0 := firstS 0 (by decide); have a1 := firstS 1 (by decide)
    have b0 := firstT 0 (by decide); have b1 := firstT 1 (by decide)
    simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at a0 a1 b0 b1
    have stepS := Crypto.BlsG1Neg.ARM64.copy_pair s a0.1 a1.1 a0.2 a1.2
    have stepT := Crypto.BlsG1Neg.ARM64.copy_pair t b0.1 b1.1 b0.2 b1.2
    have fS := Crypto.BlsG1Neg.ARM64.pair_frame s
    have fT := Crypto.BlsG1Neg.ARM64.pair_frame t
    have cS := Crypto.BlsG1Neg.ARM64.pair_cursors s
    have cT := Crypto.BlsG1Neg.ARM64.pair_cursors t
    have tail := ih (fS.2.2.trans ((congrArg (·+8#64) pc).trans fT.2.2.symm))
      (fS.1.trans (stack.trans fT.1.symm))
      (cS.1.trans ((congrArg (·+16#64) src).trans cT.1.symm))
      (cS.2.trans ((congrArg (·+16#64) dst).trans cT.2.symm))
      (Crypto.BlsG1Neg.ARM64.next_grants gs) (Crypto.BlsG1Neg.ARM64.next_grants gt)
    simp only [Crypto.BlsG1Neg.ARM64.pairCode, Crypto.HMACSHA256.ARM64.decodedEvents_append]
    rw [trace, stepS, stepT, tail]


theorem one_public {s t : State} (delta : BitVec 64) (off : BitVec 12)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : WordGrants s.mem (pool s delta) (destination s off) 6)
    (gt : WordGrants t.mem (pool t delta) (destination t off) 6) :
    decodedEvents (oneCode delta off) s = decodedEvents (oneCode delta off) t := by
  have startS := one_start s delta off
  have startT := one_start t delta off
  have startPC : (oneStarted s delta off).pc = (oneStarted t delta off).pc :=
    startS.pc.trans ((congrArg (·+12#64) pc).trans startT.pc.symm)
  have startSP : (oneStarted s delta off).sp = (oneStarted t delta off).sp :=
    startS.stack.trans (stack.trans startT.stack.symm)
  have startSrc : (oneStarted s delta off).readReg64 .x11 = (oneStarted t delta off).readReg64 .x11 := by
    rw [startS.pool, startT.pool]; simp only [pool, pc]
  have startDst : (oneStarted s delta off).readReg64 .x12 = (oneStarted t delta off).readReg64 .x12 := by
    rw [startS.destination, startT.destination]; simp only [destination, stack]
  have grantsS : WordGrants (oneStarted s delta off).mem ((oneStarted s delta off).readReg64 .x11)
      ((oneStarted s delta off).readReg64 .x12) 6 := by rw [startS.mem,startS.pool,startS.destination]; exact gs
  have grantsT : WordGrants (oneStarted t delta off).mem ((oneStarted t delta off).readReg64 .x11)
      ((oneStarted t delta off).readReg64 .x12) 6 := by rw [startT.mem,startT.pool,startT.destination]; exact gt
  have copy := copy_pairs_public 3 startPC startSP startSrc startDst grantsS grantsT
  have setup : decodedEvents (oneSetup delta off) s = decodedEvents (oneSetup delta off) t := by
    simp (config := {decide := true}) [oneSetup, decodedEvents, instructionObservation, dataAccesses,
      runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, pc, stack,
      Crypto.ARM64.Imported.addWithCarry64_add, BitVec.add_assoc]
  unfold oneStarted at copy
  simp only [oneCode, Crypto.HMACSHA256.ARM64.decodedEvents_append]
  rw [setup, copy]


private def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)

theorem zero_pair_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (s0 : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (s1 : s.mem.canWrite (s.readReg64 .x12+8#64) 8 = true)
    (t0 : t.mem.canWrite (t.readReg64 .x12) 8 = true)
    (t1 : t.mem.canWrite (t.readReg64 .x12+8#64) 8 = true) :
    decodedEvents [zeroPair] s = decodedEvents [zeroPair] t := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, beq_iff_eq,
    reduceCtorEq, Bool.false_eq_true, ↓reduceIte] at s0 s1 t0 t1 dst
  rw [dst] at s0 s1
  simp (config := {decide := true}) [zeroPair, decodedEvents, instructionObservation, dataAccesses,
    runDecoded, Arm64.execInstWithSvc, Arm64.execStp, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.setMem, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.writeSized, s0, s1, t0, t1, pc, stack, dst]


private theorem zero_pair_effect (s : State)
    (low : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (high : s.mem.canWrite (s.readReg64 .x12+8#64) 8 = true) :
    let out := runDecoded [zeroPair] s
    out.mem = (s.mem.write64 (s.readReg64 .x12) 0).write64 (s.readReg64 .x12+8#64) 0 ∧
    out.readReg64 .x12 = s.readReg64 .x12+16#64 ∧ out.pc = s.pc+4#64 ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at low high
  simp (config := {decide := true}) [zeroPair, runDecoded, Arm64.execInstWithSvc, Arm64.execStp,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.setMem, State.advancePC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized, low, high]

theorem zero_pairs_public (n : Nat) {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (dst : s.readReg64 .x12 = t.readReg64 .x12)
    (gs : ∀ i < 2 * n, s.mem.canWrite (s.readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true)
    (gt : ∀ i < 2 * n, t.mem.canWrite (t.readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    decodedEvents (List.replicate n zeroPair) s = decodedEvents (List.replicate n zeroPair) t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have s0 := gs 0 (by omega); have s1 := gs 1 (by omega)
    have t0 := gt 0 (by omega); have t1 := gt 1 (by omega)
    simp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s0 s1 t0 t1
    have trace := zero_pair_public pc stack dst s0 s1 t0 t1
    have es := zero_pair_effect s s0 s1
    have et := zero_pair_effect t t0 t1
    have nextS : ∀ i < 2 * n, (runDecoded [zeroPair] s).mem.canWrite
        ((runDecoded [zeroPair] s).readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true := by
      intro i hi
      rw [es.1,es.2.1]
      have orig := gs (i+2) (by omega)
      have eq : 8 * (i + 2) = 16+8 * i := by omega
      rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc] at orig
      simpa using orig
    have nextT : ∀ i < 2 * n, (runDecoded [zeroPair] t).mem.canWrite
        ((runDecoded [zeroPair] t).readReg64 .x12 + BitVec.ofNat 64 (8 * i)) 8 = true := by
      intro i hi
      rw [et.1,et.2.1]
      have orig := gt (i+2) (by omega)
      have eq : 8 * (i + 2) = 16+8 * i := by omega
      rw [eq, BitVec.ofNat_add, ← BitVec.add_assoc] at orig
      simpa using orig
    have tail := ih (es.2.2.1.trans ((congrArg (·+4#64) pc).trans et.2.2.1.symm))
      (es.2.2.2.trans (stack.trans et.2.2.2.symm))
      (es.2.1.trans ((congrArg (·+16#64) dst).trans et.2.1.symm)) nextS nextT
    rw [show List.replicate (n+1) zeroPair = [zeroPair] ++ List.replicate n zeroPair by rfl]
    rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, Crypto.HMACSHA256.ARM64.decodedEvents_append, trace, tail]


theorem zero_public {s t : State} (off : BitVec 12) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : ∀ i : Fin 6, s.mem.canWrite (s.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (gt : ∀ i : Fin 6, t.mem.canWrite (t.sp + off.zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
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
  have ws : ∀ i < 2 * 3, a.mem.canWrite (a.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi; rw [fa.2.2.2,fa.2.2.1]; exact gs ⟨i,by omega⟩
  have wt : ∀ i < 2 * 3, b.mem.canWrite (b.readReg64 .x12+BitVec.ofNat 64 (8 * i)) 8 = true := by
    intro i hi; rw [fb.2.2.2,fb.2.2.1]; exact gt ⟨i,by omega⟩
  have tail := zero_pairs_public 3 p sp ptr ws wt
  have front : decodedEvents [setup] s = decodedEvents [setup] t := by
    simp (config := {decide := true}) [setup,decodedEvents,instructionObservation,dataAccesses,
      runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.readReg,
      Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,pc,stack,Crypto.ARM64.Imported.addWithCarry64_add]
  change decodedEvents ([setup] ++ List.replicate 3 zeroPair) s = decodedEvents ([setup] ++ List.replicate 3 zeroPair) t
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_append, Crypto.HMACSHA256.ARM64.decodedEvents_append, front, tail]


theorem init_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (gs : InitGrants s) (gt : InitGrants t) :
    decodedEvents initCode s = decodedEvents initCode t := by
  have xS := one_frame s 0xc954#64 144 gs.first
  have xT := one_frame t 0xc954#64 144 gt.first
  have xPC : (initX s).pc = (initX t).pc := xS.2.2.trans ((congrArg (·+36#64) pc).trans xT.2.2.symm)
  have xSP : (initX s).sp = (initX t).sp := xS.1.trans (stack.trans xT.1.symm)
  have yS := one_frame (initX s) 0xc930#64 192 gs.second
  have yT := one_frame (initX t) 0xc930#64 192 gt.second
  have yPC : (initY s).pc = (initY t).pc := yS.2.2.trans ((congrArg (·+36#64) xPC).trans yT.2.2.symm)
  have ySP : (initY s).sp = (initY t).sp := yS.1.trans (xSP.trans yT.1.symm)
  have first := one_public 0xc954#64 144 pc stack gs.first gt.first
  have second := one_public 0xc930#64 192 xPC xSP gs.second gt.second
  have third := zero_public 240 yPC ySP gs.zeros gt.zeros
  unfold initCode
  repeat rw [Crypto.HMACSHA256.ARM64.decodedEvents_append]
  change (decodedEvents (oneCode 0xc954#64 144) s ++ decodedEvents (oneCode 0xc930#64 192) (initX s)) ++
      decodedEvents (zeroCode 240) (initY s) =
    (decodedEvents (oneCode 0xc954#64 144) t ++ decodedEvents (oneCode 0xc930#64 192) (initX t)) ++
      decodedEvents (zeroCode 240) (initY t)
  rw [first,second,third]

#print axioms init_public

#print axioms zero_public

#print axioms zero_pairs_public

#print axioms zero_pair_public

#print axioms one_public

#print axioms copy_pairs_public

#print axioms copy_pair_public
end Crypto.BlsG1Mul.ARM64
