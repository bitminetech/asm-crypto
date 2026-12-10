import Proofs.BlsG1InSubgroup.ARMResult
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.BlsG1Add.ARMSelectorScanTrace

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsG1Add.ARM64 (infinityEvents equalityEvents equalityPair loadPair isZero logic)
open Crypto.BlsG1Double.ARM64 (observation pairAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)

def StartProbe.publicRegs : StartProbe → List (BitVec 5)
  | .original => [19]
  | .product | .sum => []

theorem StartProbe.observations (probe : StartProbe) (s : State)
    (read : Reads s.mem (probe.scan.address s)) :
    decodedEvents probe.code s = infinityEvents s.pc s.sp (probe.scan.address s) := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases probe <;>
    simp (config := {decide := true}) [StartProbe.scan,Probe.address,Probe.src,Probe.offset,State.readReg64,
      Arm64.RegFile.read,BitVec.add_assoc] at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    simp (config := {decide := true}) [StartProbe.code,StartProbe.scan,Probe.address,Probe.src,Probe.offset,
      Probe.scan,infinityEvents,observation,pairAccesses,decodedEvents,instructionObservation,dataAccesses,Arm64.MemWidth.bytes,
      isZero,BlsG1Add.ARM64.compare,pInfinity,tFinite,zeroProbe,BlsG1Double.ARM64.testPair,addImm,
      Crypto.X25519.Mul.ARM64.movz,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,Arm64.execCondSelect,State.setPState,Arm64.execMoveWide,Arm64.execLdp,
      Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
      State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Memory.readSized,BitVec.add_assoc,
      BitVec.or_assoc,addWithCarry64_add,r₀,r₁,r₂,r₃,r₄,r₅]

theorem probes_paired {base : Word} {s t : State} (probe : StartProbe)
    (leftPC : s.pc = base+BitVec.ofNat 64 probe.position)
    (rightPC : t.pc = base+BitVec.ofNat 64 probe.position)
    (leftCode : (wrapperImageAt base (.wrapper)).CodeLoaded s.mem)
    (rightCode : (wrapperImageAt base (.wrapper)).CodeLoaded t.mem)
    (leftLive : s.status = .Running) (rightLive : t.status = .Running)
    (leftRead : Reads s.mem (probe.scan.address s)) (rightRead : Reads t.mem (probe.scan.address t))
    (sameRegs : PublicRegisters probe.publicRegs s t) :
    ∃ events, LinkedExecution (wrapperImageAt base) s events (runDecoded probe.code s) ∧
      LinkedExecution (wrapperImageAt base) t events (runDecoded probe.code t) := by
  have check : checkStraightLine wrapperProgram probe.position probe.code = true := by cases probe <;> decide +kernel
  obtain ⟨a,_,_,left,_,_,_,_,hA,_⟩ := start_probe probe leftPC leftCode leftLive leftRead
  obtain ⟨b,_,_,right,_,_,_,_,hB,_⟩ := start_probe probe rightPC rightCode rightLive rightRead
  have liveA : (runDecoded probe.code s).status = .Running := hA ▸ left.live.trans leftLive
  have liveB : (runDecoded probe.code t).status = .Running := hB ▸ right.live.trans rightLive
  obtain ⟨e,execA⟩ := fragment_replay check leftPC leftCode liveA
  obtain ⟨f,execB⟩ := fragment_replay check rightPC rightCode liveB
  have addresses : probe.scan.address s = probe.scan.address t := by
    cases probe
    · have ptr : s.readReg64 .x19 = t.readReg64 .x19 := sameRegs.values 19#5 (by decide)
      unfold StartProbe.scan Probe.address Probe.src Probe.offset
      rw [ptr]
    · change s.sp+96#64 = t.sp+96#64
      rw [sameRegs.stack]
    · change s.sp+144#64 = t.sp+144#64
      rw [sameRegs.stack]
  have same : e = f := by
    rw [execA.decoded_events,execB.decoded_events,probe.observations s leftRead,probe.observations t rightRead,
      sameRegs.pc,sameRegs.stack,addresses]
  have runA := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) execA
    (checkStraightLine_permitted check)
  have runB := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) execB
    (checkStraightLine_permitted check)
  exact ⟨e,runA,same.symm ▸ runB⟩

theorem store_public_code : checkPublicFragment [20#5] resultTail = true := by decide +kernel

theorem x_compare_observations (s : State)
    (a : Reads s.mem (s.sp+288#64)) (b : Reads s.mem (s.sp+240#64)) :
    decodedEvents xMatches s = equalityEvents s.pc s.sp (s.sp+288#64) (s.sp+240#64) ++
      [observation (s.pc+92#64) s.sp []] := by
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have a₅ := a 5
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  have b₅ := b 5
  simp (config := {decide := true}) [BitVec.add_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅
  simp (config := {decide := true}) [equalityEvents,observation,pairAccesses,decodedEvents,instructionObservation,
    dataAccesses,Arm64.MemWidth.bytes,xMatches,equalityPair,loadPair,addImm,logic,
    Crypto.X25519.Mul.ARM64.movz,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,Arm64.execCondSelect,State.setPState,Arm64.execMoveWide,Arm64.execLdp,Arm64.execLogicalShift,
    Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Memory.readSized,
    BitVec.add_assoc,BitVec.or_assoc,addWithCarry64_add,a₀,a₁,a₂,a₃,a₄,a₅,b₀,b₁,b₂,b₃,b₄,b₅]

theorem store_observations (s : State) (write : s.mem.canWrite (s.readReg64 .x20) 8 = true) :
    decodedEvents resultTail s =
    [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
      observation (s.pc+8#64) s.sp [⟨true, s.readReg64 .x20, 8⟩],
      observation (s.pc+12#64) s.sp []] := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, Arm64.RegFile.read] at write
  simp (config := {decide := true}) [observation, decodedEvents, instructionObservation, dataAccesses,
    resultTail, logic, Crypto.X25519.Mul.ARM64.movz, runDecoded, Arm64.execInstWithSvc, Arm64.execStr,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execMoveWide,
    Arm64.evalAddrMode, Arm64.checkRegSPAligned, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
    Arm64.MemWidth.bytes, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
    State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
    BitVec.add_assoc, write]

end Crypto.BlsG1InSubgroup.ARM64
