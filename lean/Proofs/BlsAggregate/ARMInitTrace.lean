import Proofs.BlsAggregate.ARMPrepare
import Proofs.BlsAggregate.ARMLinked

set_option maxRecDepth 22000
set_option maxHeartbeats 3900000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append decodedEvents_length)
open Crypto.Poly1305.ARM64 (addImm run_append)

theorem init_path (base : Address) (s : State)
    (code : (wrapper base).CodeLoaded s.mem) (pc : s.pc = base + 48#64)
    (live : (prepared s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents setup s) (prepared s) := by
  rw [← prepared_code] at live ⊢
  exact segment fragments.2.1 pc code live

theorem init_observations (base : Address) (s : State) (pc : s.pc = base + 52#64)
    (grants : InitGrants base s) :
    decodedEvents initCode s =
      copyOneEvents (base+52#64) s.sp (base+30864#64) s.sp ++
      zeroEvents (base+88#64) s.sp (ZeroSite.infinityX.dest s.sp) ZeroSite.infinityX.pairs ++
      copyOneEvents (base+104#64) s.sp (base+30864#64) (s.sp+96#64) ++
      zeroEvents (base+140#64) s.sp (ZeroSite.infinityYZ.dest s.sp) ZeroSite.infinityYZ.pairs := by
  have x := write_one .infinityX base s pc grants.x
  have xz := zero_output .infinityX (putX s) grants.xHigh
  have pcX : (putX s).pc = base + 88#64 := by rw [putX,x.pc,pc,BitVec.add_assoc];rfl
  have next : (initX s).pc = base + 104#64 := by
    rw [initX,xz.2.1,pcX]
    simp only [BitVec.add_assoc]
    rfl
  have y := write_one .infinityY base (initX s) next grants.y
  have yz := zero_output .infinityYZ (putY s) grants.yz
  have pcY : (putY s).pc = base + 140#64 := by rw [putY,y.pc,next,BitVec.add_assoc];rfl
  have spX : (putX s).sp = s.sp := x.stack
  have spXz : (initX s).sp = s.sp := xz.2.2.1.trans spX
  have spY : (putY s).sp = s.sp := y.stack.trans spXz
  have dx : OneSite.infinityX.dest s = s.sp := by
    change s.sp + 0#64 = _
    rw [BitVec.add_zero]
  have dy : OneSite.infinityY.dest (initX s) = s.sp + 96#64 := by
    change (initX s).sp + 96#64 = _
    rw [spXz]
  simp only [initCode,decodedEvents_append,run_append]
  change decodedEvents OneSite.infinityX.code s ++ decodedEvents (zeroCode .infinityX) (putX s) ++
    decodedEvents OneSite.infinityY.code (initX s) ++ decodedEvents (zeroCode .infinityYZ) (putY s) = _
  rw [one_observations .infinityX base s pc grants.x,xz.2.2.2.2,one_observations .infinityY base _ next grants.y,
    yz.2.2.2.2,pcX,pcY,spX,spY,dx,dy,next,spXz,pc]
  rfl

theorem setup_observations (base : Address) (s t : State) (pc : s.pc = base + 48#64)
    (pc' : t.pc = base + 48#64) (sp : s.sp = t.sp)
    (a : InitGrants base (starting s)) (b : InitGrants base (starting t)) :
    decodedEvents setup s = decodedEvents setup t ∧ (decodedEvents setup s).length = 35 := by
  have h (x : State) (atPC : x.pc = base + 48#64) :
      (starting x).pc = base + 52#64 ∧ (starting x).sp = x.sp := by
    obtain ⟨_,_,_,_,stack,p,_⟩ := first_effect x
    exact ⟨by rw [starting,p,atPC,BitVec.add_assoc];rfl,stack⟩
  obtain ⟨u,v⟩ := h s pc
  obtain ⟨w,z⟩ := h t pc'
  have first : decodedEvents [firstSignature] s = decodedEvents [firstSignature] t := by
    simp [firstSignature,decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
      Arm64.execAddSubShift,Arm64.evalAddSub,State.advancePC,State.writeReg,State.writeReg64,pc,pc',sp]
  have last : ∀ x y : State, x.pc = y.pc → x.sp = y.sp →
      decodedEvents selectBuffers x = decodedEvents selectBuffers y := by
    intro x y p r
    simp [selectBuffers,addImm,decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.evalAddSub,State.advancePC,State.writeReg,State.writeReg64,p,r]
  refine ⟨?_,by rw [decodedEvents_length];decide +kernel⟩
  have left := init_effect base _ u a
  have right := init_effect base _ w b
  have eq := last _ _ (left.pc.trans right.pc.symm) (by rw [left.stack,right.stack,v,z,sp])
  rw [show setup = [firstSignature] ++ (initCode ++ selectBuffers) from setup_bytes,
    decodedEvents_append [firstSignature] _ s,decodedEvents_append [firstSignature] _ t,first]
  change _ ++ decodedEvents (initCode ++ selectBuffers) (starting s) =
    _ ++ decodedEvents (initCode ++ selectBuffers) (starting t)
  rw [decodedEvents_append,decodedEvents_append,init_run,init_run,eq,
    init_observations _ _ u a,init_observations _ _ w b,v,z,sp]

#print axioms init_path
#print axioms init_observations
#print axioms setup_observations

end Crypto.BlsAggregate.ARM64
