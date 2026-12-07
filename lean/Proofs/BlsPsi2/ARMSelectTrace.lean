import Proofs.BlsPsi2.ARMSelectMany
import Proofs.BlsPsi2.ARMLinked
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted decodeAt
  fragment_replay run_append routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def beforeBranch : List Instr := selectWords ++ [decrement]
def selectSite (second : Bool) : Nat := if second then 232 else 164
def wrapperImage : Address → Program := routineImage arm64Instructions

theorem select_decoded (second : Bool) :
    checkStraightLine wrapperImage (selectSite second) beforeBranch = true ∧
      decodeAt wrapperImage (selectSite second+40) = some loopBack := by
  cases second <;> decide +kernel

private theorem decrement_geometry (s : State) :
    (execute decrement s).pc = s.pc+4#64 ∧
      (execute decrement s).sp = s.sp ∧ (execute decrement s).status = s.status := by
  simp [decrement,execute,execInstWithSvc,execAddSubImm,evalAddSub,State.advancePC,
    State.readReg,State.writeReg,State.writeReg64,State.setPState,RegFile.write]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem select_prefix_trace (s : State) (rights : SelectPermits s) :
    decodedEvents selectWords s = (selectionTrace s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) 1).take 9 := by
  obtain ⟨r0,r1,r2,r3,w0,w1⟩ := rights
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at r0 r1 r2 r3 w0 w1
  simp (config := {decide := true}) [selectWords,selectionTrace,bitwise,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execInstWithSvc,execLdp,execStp,execLogicalShift,evalLogical,shiftVal,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.setMem,Memory.readSized,Memory.writeSized,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    r0,r1,r2,r3,w0,w1,BitVec.add_assoc]

theorem select_iteration_trace (s : State) (permissions : SelectPermits s) {finite : Bool}
    (mask : s.readReg64 .x20 = finiteMask finite) {n : Nat}
    (lo : 1 ≤ n) (hi : n ≤ 6) (count : s.readReg64 .x15 = BitVec.ofNat 64 n) :
    decodedEvents selection s = selectionTrace s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) n := by
  let m := selectedWords s
  let next := execute decrement m
  have before : next.pc = s.pc+40#64 := by
    rw [show next.pc = m.pc+4#64 from (decrement_geometry m).1,
      show m.pc = s.pc+36#64 from rfl,BitVec.add_assoc]
    rfl
  have stack : next.sp = s.sp := (decrement_geometry m).2.1
  have endState : execute loopBack next = runDecoded selection s := by
    rw [selection,run_append,select_words s permissions]
    rfl
  have step := iteration s finite mask n lo hi count permissions
  have pc := step.next
  rw [← endState] at pc
  have endSP : (execute loopBack next).sp = s.sp := endState ▸ step.stack
  rw [selection,decodedEvents_append,select_prefix_trace s permissions,select_words s permissions]
  change _ ++ ([⟨s.pc+36#64,next.pc,s.sp,next.sp,[]⟩,
    ⟨next.pc,(execute loopBack next).pc,next.sp,(execute loopBack next).sp,[]⟩] : List InstructionObservation) = _
  rw [before,stack,pc,endSP]
  by_cases finish : n = 1 <;> simp [selectionTrace,finish]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem select_iteration_linked {base : Address} {s : State} (second : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (selectSite second)) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (permissions : SelectPermits s) {finite : Bool}
    (mask : s.readReg64 .x20 = finiteMask finite) {n : Nat}
    (lo : 1 ≤ n) (hi : n ≤ 6) (counter : s.readReg64 .x15 = BitVec.ofNat 64 n) :
    LinkedExecution (imageAt base) s (selectionTrace s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) n)
      (runDecoded selection s) := by
  let m := runDecoded beforeBranch s
  have state : m = execute decrement (selectedWords s) := by
    change runDecoded (selectWords ++ [decrement]) s = _
    rw [run_append,select_words s permissions]
    rfl
  have active : m.status = .Running := by rw [state,(decrement_geometry _).2.2]; exact live
  have site : m.pc = base+BitVec.ofNat 64 (selectSite second+40) := by
    rw [state,(decrement_geometry _).1]
    change s.pc+36#64+4#64 = _
    rw [pc,BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
    rfl
  obtain ⟨events,path⟩ := fragment_replay (select_decoded second).1 pc loaded active
  have head : LinkedExecution (imageAt base) s events m :=
    @replay_linked Image (imageAt base) Image.wrapper s m beforeBranch events path
      (checkStraightLine_permitted (select_decoded second).1)
  have yes : (imageAt base .wrapper).fetch m.pc = some loopBack := by
    have localOffset : (m.pc-base).toNat = selectSite second+40 := by
      rw [site,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by cases second <;> decide +kernel)]
    change (((imageAt base .wrapper).readWordOff (m.pc-base).toNat).bind Arm64.decode) = _
    rw [localOffset]
    change decodeAt wrapperImage (selectSite second+40) = _
    exact (select_decoded second).2
  have awake : (execute loopBack m).status = .Running := by
    unfold execute
    simp only [loopBack,execInstWithSvc]
    split <;> exact active
  have loopLocal : Crypto.Poly1305.ARM64.localInstruction loopBack = true := by decide +kernel
  have branch : LinkedExecution (imageAt base) m [instructionObservation loopBack m] (execute loopBack m) :=
    @LinkedExecution.step Image (imageAt base) m (execute loopBack m) loopBack .wrapper []
      (.localStep loopLocal) active yes (loaded_fetch_of_fetch (head.keeps_code loaded) yes) (.nil _ awake)
  have segments : selection = beforeBranch ++ [loopBack] := rfl
  rw [← select_iteration_trace s permissions mask lo hi counter,segments,run_append,decodedEvents_append,
    ← path.decoded_events]
  exact head.append branch

def selectEvents (pc sp dst src : Address) : Nat → List InstructionObservation
  | 0 => []
  | n+1 => selectEvents pc sp dst src n ++
      selectionTrace pc sp (dst+BitVec.ofNat 64 (8*(2*n)))
        (src+BitVec.ofNat 64 (8*(2*n))) (6-n)

theorem select_many_linked {base : Address} {s : State} (second : Bool)
    (entry : s.pc = base+BitVec.ofNat 64 (selectSite second))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (rights : RegionPermits s) (finite : Bool) (mask : s.readReg64 .x20 = finiteMask finite)
    (count : s.readReg64 .x15 = 6#64) (n : Nat) (fits : n ≤ 6) :
    LinkedExecution (imageAt base) s
      (selectEvents s.pc s.sp (s.readReg64 .x13) (s.readReg64 .x14) n) (selectMany s n) := by
  induction n with
  | zero => exact .nil s live
  | succ n ih =>
    let middle := selectMany s n
    have earlier := ih (by omega)
    have progress : SelectedMany s middle finite n := select_many rights finite mask count n (by omega)
    have currentPC : middle.pc = s.pc := by rw [progress.pc,if_neg (by omega : n ≠ 6)]
    have currentLive : middle.status = .Running := progress.active.trans live
    have last := select_iteration_linked second (currentPC.trans entry) (earlier.keeps_code loaded)
      currentLive (iteration_permits rights progress (by omega)) (progress.mask.trans mask)
      (by omega : 1 ≤ 6-n) (by omega) progress.cnt
    rw [currentPC,progress.stack,progress.dst,progress.src] at last
    exact earlier.append last

end Crypto.BlsPsi2.ARM64
