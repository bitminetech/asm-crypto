import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.BlsG1InSubgroup.ARMCompareStore
import Proofs.BlsG1InSubgroup.ARMWrapperProbe
import Proofs.BlsG1Add.ARMSelectorScan

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (addImm run_append fragment_replay checkStraightLine_permitted)
open Crypto.BlsG1Add.ARM64 (ScanEffect boolWord isZero logic)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)

private theorem scan_append {s t u : State} {a b : Word} (x : ScanEffect s t a) (y : ScanEffect t u b) :
    ScanEffect s u (a+b) :=
  ⟨y.mem.trans x.mem,y.sp.trans x.sp,by rw [y.pc,x.pc,BitVec.add_assoc],y.live.trans x.live⟩

private def xPointers : List Instr :=
  [addImm .x13 .sp 288,addImm .x14 .sp 240,.moveWide .W64 .MOVZ .x15 0#16 0]

private theorem x_pointers (s : State) :
    let t := runDecoded xPointers s
    ScanEffect s t 12#64 ∧ t.readReg64 .x13 = s.sp+288#64 ∧ t.readReg64 .x14 = s.sp+240#64 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp (config := {decide := true}) [xPointers,addImm,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execMoveWide,State.readReg,State.readReg64,
      State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
      BitVec.add_assoc,addWithCarry64_add]

private theorem x_pair (s : State)
    (a₀ : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (a₁ : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true)
    (b₀ : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (b₁ : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true) :
    let t := runDecoded BlsG1Add.ARM64.equalityPair s
    ScanEffect s t 24#64 ∧ t.readReg64 .x13 = s.readReg64 .x13+16#64 ∧
      t.readReg64 .x14 = s.readReg64 .x14+16#64 := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at a₀ a₁ b₀ b₁
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩ <;>
    simp (config := {decide := true}) [BlsG1Add.ARM64.equalityPair,BlsG1Add.ARM64.loadPair,
      logic,runDecoded,Arm64.execInstWithSvc,Arm64.execLdp,Arm64.execLogicalShift,Arm64.evalLogical,
      Arm64.shiftVal,Arm64.shift64,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Memory.readSized,BitVec.add_assoc,a₀,a₁,b₀,b₁]

private def xFinish : List Instr := isZero .x15 .x9 ++ [logic .AND .x22 .x22 .x9]

private theorem x_finish (s : State) : ScanEffect s (runDecoded xFinish s) 12#64 := by
  constructor <;>
    simp (config := {decide := true}) [xFinish,isZero,BlsG1Add.ARM64.compare,logic,runDecoded,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,
      Arm64.shift64,Arm64.execCondSelect,State.readReg,State.readReg64,State.writeReg,
      State.writeReg64,State.setPState,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]

private theorem x_frame (s : State) (a : Reads s.mem (s.sp+288#64)) (b : Reads s.mem (s.sp+240#64)) :
    ScanEffect s (runDecoded xMatches s) 96#64 := by
  let first := runDecoded xPointers s
  let second := runDecoded BlsG1Add.ARM64.equalityPair first
  let third := runDecoded BlsG1Add.ARM64.equalityPair second
  let fourth := runDecoded BlsG1Add.ARM64.equalityPair third
  obtain ⟨p₀,l₀,r₀⟩ := x_pointers s
  have firstMem : first.mem = s.mem := p₀.mem
  have l0 : first.readReg64 .x13 = s.sp+288#64 := l₀
  have r0 : first.readReg64 .x14 = s.sp+240#64 := r₀
  obtain ⟨p₁,l₁,r₁⟩ := x_pair first
    (by rw [firstMem,l0]; simpa using a 0)
    (by rw [firstMem,l0]; exact a 1)
    (by rw [firstMem,r0]; simpa using b 0)
    (by rw [firstMem,r0]; exact b 1)
  have secondMem : second.mem = s.mem := p₁.mem.trans p₀.mem
  have l1 : second.readReg64 .x13 = (s.sp+288#64)+16#64 := l₁.trans (congrArg (·+16#64) l₀)
  have r1 : second.readReg64 .x14 = (s.sp+240#64)+16#64 := r₁.trans (congrArg (·+16#64) r₀)
  obtain ⟨p₂,l₂,r₂⟩ := x_pair second
    (by rw [secondMem,l1]; exact a 2)
    (by rw [secondMem,l1,BitVec.add_assoc]; exact a 3)
    (by rw [secondMem,r1]; exact b 2)
    (by rw [secondMem,r1,BitVec.add_assoc]; exact b 3)
  have thirdMem : third.mem = s.mem := p₂.mem.trans secondMem
  have l2 : third.readReg64 .x13 = (s.sp+288#64)+32#64 := by rw [show third.readReg64 .x13 = _ from l₂,l1,BitVec.add_assoc]; rfl
  have r2 : third.readReg64 .x14 = (s.sp+240#64)+32#64 := by rw [show third.readReg64 .x14 = _ from r₂,r1,BitVec.add_assoc]; rfl
  obtain ⟨p₃,_,_⟩ := x_pair third
    (by rw [thirdMem,l2]; exact a 4)
    (by rw [thirdMem,l2,BitVec.add_assoc]; exact a 5)
    (by rw [thirdMem,r2]; exact b 4)
    (by rw [thirdMem,r2,BitVec.add_assoc]; exact b 5)
  have ops : xMatches = xPointers ++ (BlsG1Add.ARM64.equalityPair ++
      (BlsG1Add.ARM64.equalityPair ++ (BlsG1Add.ARM64.equalityPair ++ xFinish))) := by decide +kernel
  rw [ops,run_append,run_append,run_append,run_append]
  exact scan_append (scan_append (scan_append (scan_append p₀ p₁) p₂) p₃) (x_finish fourth)

private theorem and_guard (s : State) :
    (runDecoded [logic .AND .x22 .x22 .x9] s).readReg64 .x22 = s.readReg64 .x22 &&& s.readReg64 .x9 := by
  simp (config := {decide := true}) [logic,runDecoded,Arm64.execInstWithSvc,Arm64.execLogicalShift,
    Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,State.writeReg,State.readReg,State.writeReg64,
    State.readReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write]

theorem x_compare {base : Word} {s : State}
    (site : s.pc = base+256#64) (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (a : Reads s.mem (s.sp+288#64)) (b : Reads s.mem (s.sp+240#64)) :
    ∃ t events, LinkedExecution (wrapperImageAt base) s events t ∧ ScanEffect s t 96#64 ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.readReg64 .x22 = s.readReg64 .x22 &&& boolWord
        ((readWords s.mem (s.sp+288#64)).value == (readWords s.mem (s.sp+240#64)).value) ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents xMatches s := by
  let tested := runDecoded (xScan ++ isZero .x15 .x9) s
  let t := runDecoded xMatches s
  have executed : t = runDecoded [logic .AND .x22 .x22 .x9] tested := by
    have pieces : xMatches = (xScan ++ isZero .x15 .x9) ++ [logic .AND .x22 .x22 .x9] := by decide +kernel
    rw [show t = runDecoded xMatches s from rfl,pieces,run_append]
  have effects := x_frame s a b
  have finalLive : t.status = .Running := effects.live.trans live
  have bytes := wrapper_fragments.2.2.2.2.1
  obtain ⟨events,replay⟩ := fragment_replay bytes site loaded finalLive
  have path := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) replay
    (checkStraightLine_permitted bytes)
  have stable := decoded_register_frame (fun r => decide (19 ≤ r ∧ r ≤ 21)) xMatches s (by decide +kernel)
  have guard := decoded_register_frame (fun r => r == 22) (xScan ++ isZero .x15 .x9) s (by decide +kernel)
  refine ⟨t,events,path,effects,stable.regs 19 (by decide),stable.regs 20 (by decide),stable.regs 21 (by decide),?_,replay.decoded_events⟩
  have prior : tested.readReg64 .x22 = s.readReg64 .x22 := guard.regs 22 (by decide)
  have bit : tested.readReg64 .x9 = _ := x_equality s a b
  rw [executed,and_guard,prior,bit]

inductive StartProbe where
  | original
  | product
  | sum

def StartProbe.code : StartProbe → List Instr
  | .original => pInfinity
  | .product => tFinite
  | .sum => Probe.sum.scan ++ isZero .x9 .x9

def StartProbe.position : StartProbe → Nat
  | .original => 40
  | .product => 124
  | .sum => 432

def StartProbe.scan : StartProbe → Probe
  | .original => .input
  | .product => .product
  | .sum => .sum

def StartProbe.flag : StartProbe → Arm64.Reg
  | .original => .x21
  | .product => .x22
  | .sum => .x9

def StartProbe.test (site : StartProbe) (zero : Bool) : Bool :=
  match site with
  | .original | .sum => zero
  | .product => !zero

private theorem probe_frame (probe : StartProbe) (s : State)
    (read : Reads s.mem (probe.scan.address s)) :
    ScanEffect s (runDecoded probe.code s) 52#64 := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases probe <;>
    simp (config := {decide := true}) [StartProbe.scan,Probe.address,Probe.src,Probe.offset,
      State.readReg64,Arm64.RegFile.read,BitVec.add_assoc] at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    constructor <;>
    simp (config := {decide := true}) [StartProbe.code,Probe.scan,Probe.src,Probe.offset,isZero,BlsG1Add.ARM64.compare,pInfinity,tFinite,zeroProbe,BlsG1Double.ARM64.testPair,
      addImm,Crypto.X25519.Mul.ARM64.movz,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
      Arm64.execMoveWide,Arm64.execLdp,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.execCondSelect,
      State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setPState,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Memory.readSized,BitVec.add_assoc,BitVec.or_assoc,addWithCarry64_add,
      r₀,r₁,r₂,r₃,r₄,r₅]

theorem start_probe {base : Word} {s : State} (probe : StartProbe)
    (atPC : s.pc = base+BitVec.ofNat 64 probe.position)
    (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (read : Reads s.mem (probe.scan.address s)) :
    ∃ t events, LinkedExecution (wrapperImageAt base) s events t ∧ ScanEffect s t 52#64 ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      (probe = .product → t.readReg64 .x21 = s.readReg64 .x21) ∧
      (t.readReg64 probe.flag = boolWord (probe.test ((readWords s.mem (probe.scan.address s)).value == 0))) ∧
      t = runDecoded probe.code s ∧ events = Crypto.HMACSHA256.ARM64.decodedEvents probe.code s := by
  let t := runDecoded probe.code s
  have view := probe_frame probe s read
  have running : t.status = .Running := view.live.trans live
  have check : Crypto.Poly1305.ARM64.checkStraightLine wrapperProgram probe.position probe.code = true := by
    cases probe <;> decide +kernel
  obtain ⟨events,replay⟩ := fragment_replay check atPC loaded running
  have run := replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) replay
    (checkStraightLine_permitted check)
  have regs := decoded_register_frame (fun r => r == 19 || r == 20) probe.code s (by cases probe <;> decide +kernel)
  refine ⟨t,events,run,view,regs.regs 19 (by decide),regs.regs 20 (by decide),?_,?_,rfl,replay.decoded_events⟩
  · intro h
    subst probe
    exact (decoded_register_frame (fun r => r == 21) tFinite s (by decide +kernel)).regs 21 (by decide)
  · cases probe
    · exact p_infinity s read
    · exact t_nonzero s read
    · exact Probe.sum.zero_result s 9#5 (by decide) read

end Crypto.BlsG1InSubgroup.ARM64
