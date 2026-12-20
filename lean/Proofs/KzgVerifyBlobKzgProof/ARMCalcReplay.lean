import Proofs.KzgVerifyBlobKzgProof.ARMCalcOps
import Proofs.KzgVerifyBlobKzgProof.ARMCalcSteps

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage fragment_replay checkStraightLine_permitted)
open Crypto.BlsExpandMessageXmd.ARM64 (observations)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
open Crypto.KzgVerifyBlobKzgProof.Image

open Crypto.BlsExpandMessageXmd.ARM64 (load)

open Crypto.Poly1305.ARM64 (addImm)



def literalAccess (c : Calculation) (pc : BitVec 64) : List DataAccess :=
  match c with
  | .challenge => [⟨false,pc + 18712#64,8⟩]
  | .evaluate => []

def capacityEvent (c : Calculation) (pc sp : BitVec 64) : InstructionObservation :=
  ⟨pc,pc + 4#64,sp,sp,literalAccess c pc⟩

structure CapacityStep (base : BitVec 64) (c : Calculation) (s : State)
    (e : InstructionObservation) (t : State) : Prop where
  live : s.status = .Running
  linked : (imageAt base .wrapper).fetch s.pc = some (capacityOp c)
  fetched : (imageAt base .wrapper).fetchMem s.mem s.pc = some (capacityOp c)
  input : Literal c s
  effect : t = execInstWithSvc noSyscalls (capacityOp c) s
  event : e = ⟨s.pc,t.pc,s.sp,t.sp,literalAccess c s.pc⟩
  allowed : ∀ a ∈ e.accesses, a.Allowed s.mem

theorem capacity_step {base : BitVec 64} (c : Calculation) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c + 20))
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running)
    (literal : Literal c s) :
    CapacityStep base c s (capacityEvent c s.pc s.sp) (sized c s) := by
  have fit : argPC c + 20 < 2^64 := by cases c <;> decide
  have offset : (s.pc - base).toNat = argPC c + 20 := by
    rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have declared : (imageAt base .wrapper).fetch s.pc = some (capacityOp c) := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact (calc_checked c).2.1
  refine ⟨live,declared,loaded_fetch_of_fetch loaded declared,literal,(capacity_effect c s literal).symm,rfl,?_⟩
  cases c <;> simp [capacityEvent,literalAccess,DataAccess.Allowed]
  exact literal.1

def prefixLog (s : State) := observations s.pc s.sp (s.pc+20#64) [[],[],[],[]]

theorem prefix_events (c : Calculation) (s : State) :
    decodedEvents (calcPrefix c) s = prefixLog s := by
  cases c <;> simp (config := {decide := true}) [calcPrefix,prefixLog,observations,decodedEvents,
    instructionObservation,dataAccesses,execInstWithSvc,addImm,move,execAddSubImm,evalAddSub,execLogicalShift,evalLogical,
    State.writeReg,State.writeReg64,State.advancePC,BitVec.add_assoc]

theorem prefix_linked {base : BitVec 64} (c : Calculation) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c)) (live : s.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (prefixLog s) (prefixed c s) := by
  obtain ⟨ev,run⟩ := fragment_replay (calc_checked c).1 pc image (by rw [calc_prefix]; cases c <;> exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (calc_checked c).1)
  rw [replay_observes run,prefix_events,calc_prefix] at path
  exact path

def storeLog (s : State) : List InstructionObservation :=
  [⟨s.pc,s.pc+4#64,s.sp,s.sp,[⟨true,s.readReg64 .x2,8⟩]⟩]

theorem store_events (s : State) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    decodedEvents [capacityStore] s = storeLog s := by
  simp (config := {decide := true}) [capacityStore,storeLog,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.advancePC,State.setMem,grant]

theorem store_linked {base : BitVec 64} (c : Calculation) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (argPC c + 24)) (live : s.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded s.mem) (grant : s.mem.canWrite (s.readReg64 .x2) 8 = true) :
    LinkedExecution (imageAt base) s (storeLog s) (stored s) := by
  obtain ⟨ev,run⟩ := fragment_replay (calc_checked c).2.2 pc image (by rw [store_effect s grant];exact live)
  have path := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted (calc_checked c).2.2)
  rw [replay_observes run,store_events s grant,store_effect s grant] at path
  exact path

#print axioms capacity_step
#print axioms prefix_events
#print axioms prefix_linked
#print axioms store_events
#print axioms store_linked

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Wrapper.Follow
