import Proofs.BlsPsi.ARMMulChild
import Proofs.BlsPsi.ARMGeometry
import Proofs.BlsPsi.ARMDispatch

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def mulSite (y : Bool) : Site := if y then .mulY else .mulX

def mulEntered (y : Bool) (s : State) := entered (mulSite y) (mulReady y s)

def mulArgsSite (y : Bool) : Nat := if y then 248 else 188

def mulSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

private theorem mul_setup_events (y : Bool) (s : State) :
    decodedEvents (mulArgs y) s = mulSetupEvents s.pc s.sp := by
  simp [mulArgs,mulSetupEvents,decodedEvents,instructionObservation,dataAccesses,addImm,
    execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem mul_entered {base : Address} {y : Bool} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 (mulArgsSite y))
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s
      (mulSetupEvents s.pc s.sp ++ [dispatchEvent base s.sp (mulSite y)]) (mulEntered y s) := by
  have args := (mul_arguments s y).1
  have dec : checked (mulArgsSite y) (mulArgs y) = true := by cases y <;> decide +kernel
  have atCall : (mulReady y s).pc = base+BitVec.ofNat 64 (mulSite y).offset := by
    rw [args.pc,pc,BitVec.add_assoc]
    cases y <;> rfl
  obtain ⟨seen,walk⟩ := fragment_replay dec pc loaded (args.active.trans live)
  have between := @replay_linked Image (imageAt base) .wrapper s (mulReady y s) _ seen walk
    (checkStraightLine_permitted dec)
  have branch := dispatch_run atCall (args.active.trans live) (between.keeps_code loaded)
  rw [walk.decoded_events,mul_setup_events] at between
  rw [args.sp] at branch
  exact between.append branch

theorem mul_entered_pc {base : Address} {y : Bool} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 (mulArgsSite y)) :
    (mulEntered y s).pc = multiplyAt base := by
  have atCall : (mulReady y s).pc = base+BitVec.ofNat 64 (mulSite y).offset := by
    rw [(mul_arguments s y).1.pc,pc,BitVec.add_assoc]
    cases y <;> rfl
  exact (dispatch_pc atCall).trans (by cases y <;> rfl)

structure MulPointers (y : Bool) (s t : State) : Prop where
  result : t.readReg64 .x0 = s.sp+coordinateOffset y
  constant : t.readReg64 .x1 = s.readReg64 .x21+coordinateOffset y
  temporary : t.readReg64 .x2 = s.sp+192#64
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status

theorem mul_pointers (y : Bool) (s : State) : MulPointers y s (mulEntered y s) := by
  have setup := mul_arguments s y
  exact ⟨(entered_register _ _ .x0 (by decide)).trans setup.2.1,
    (entered_register _ _ .x1 (by decide)).trans setup.2.2.1,
    (entered_register _ _ .x2 (by decide)).trans setup.2.2.2,(entered_sp _ _).trans setup.1.sp,
    (entered_mem _ _).trans setup.1.mem,(entered_active _ _).trans setup.1.active⟩

def resultCoordinate (s : State) (y : Bool) : Region := regionSlice (scratch s) (if y then 96 else 0) 96
def mulTemporary (s : State) : Region := regionSlice (scratch s) 192 96
def mulConstant (base : Address) (y : Bool) : Region := regionSlice (multipliersArea base) (if y then 96 else 0) 96
def mulFrame (s : State) : Region := regionSlice (frame s) 1168 384

theorem mul_frame_shape (s : State) : mulFrame s = ⟨s.sp-384#64-384#64,384⟩ := by
  unfold mulFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  congr 1
  change s.sp-768#64 = s.sp-384#64-384#64
  bv_omega

theorem mul_frame_valid {base : Address} (c : Invocation base) : (mulFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1168+384 ≤ 1936; decide)

theorem mul_frame_inside {base : Address} (c : Invocation base) {p : Address} :
    (mulFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1168+384 ≤ 1936; decide) p

theorem mul_frame_scratch {base : Address} (c : Invocation base) :
    (mulFrame c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1552+288 ≤ 1936; decide)

theorem mul_result_shape (s : State) (y : Bool) :
    resultCoordinate s y = ⟨s.sp-384#64+coordinateOffset y,96⟩ := by
  rw [resultCoordinate,scratch_shape]
  cases y <;> rfl

theorem mul_constant_shape (base : Address) (y : Bool) :
    mulConstant base y = ⟨(multipliersArea base).base+coordinateOffset y,96⟩ := by
  cases y <;> rfl

theorem mul_temp_shape (s : State) : mulTemporary s = ⟨s.sp-384#64+192#64,96⟩ := by
  rw [mulTemporary,scratch_shape]
  rfl

theorem mul_result_valid {base : Address} (c : Invocation base) (y : Bool) : (resultCoordinate c.cpu y).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c)
    (by change (if y then 96 else 0)+96 ≤ 288; cases y <;> decide)

theorem mul_result_inside {base : Address} (c : Invocation base) (y : Bool) {p : Address} :
    (resultCoordinate c.cpu y).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c)
    (by change (if y then 96 else 0)+96 ≤ 288; cases y <;> decide) p

theorem mul_temp_valid {base : Address} (c : Invocation base) : (mulTemporary c.cpu).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change 192+96 ≤ 288; decide)

theorem mul_temp_inside {base : Address} (c : Invocation base) {p : Address} :
    (mulTemporary c.cpu).Contains p → (scratch c.cpu).Contains p :=
  regionSlice_inside _ _ _ (scratch_valid c) (by change 192+96 ≤ 288; decide) p

theorem mul_const_valid {base : Address} (c : Invocation base) (y : Bool) : (mulConstant base y).Valid :=
  regionSlice_valid _ _ _ c.multipliersValid (by change (if y then 96 else 0)+96 ≤ 192; cases y <;> decide)

theorem mul_const_inside {base : Address} (c : Invocation base) (y : Bool) {p : Address} :
    (mulConstant base y).Contains p → (multipliersArea base).Contains p :=
  regionSlice_inside _ _ _ c.multipliersValid (by change (if y then 96 else 0)+96 ≤ 192; cases y <;> decide) p

theorem mul_result_temp_separate {base : Address} (c : Invocation base) (y : Bool) :
    (resultCoordinate c.cpu y).Disjoint (mulTemporary c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (scratch_valid c)
    (by change (if y then 96 else 0)+96 ≤ 192; cases y <;> decide) (by change 192+96 ≤ 288; decide)

end Crypto.BlsPsi.ARM64
