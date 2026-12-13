import Proofs.BlsPsi.ARMRealCopy
import Proofs.BlsPsi.ARMNegChild
import Proofs.BlsPsi.ARMDispatch

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine_permitted)
open Crypto.BlsFp12Conjugate (copied_outside)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords fieldRegion)

def negSite (y : Bool) : Site := if y then .negY else .negX

def negEntered (y : Bool) (s : State) := entered (negSite y) (negReady y s)

def negSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

private theorem neg_setup_events (y : Bool) (s : State) :
    decodedEvents (negArgs y) s = negSetupEvents s.pc s.sp := by
  simp [negArgs,negSetupEvents,decodedEvents,instructionObservation,dataAccesses,addImm,
    execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem neg_entered {base : Address} {y : Bool} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 (realSite y+32))
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s
      (negSetupEvents s.pc s.sp ++ [dispatchEvent base s.sp (negSite y)]) (negEntered y s) := by
  have setup := (neg_arguments s y).1
  have checkedArgs : checked (realSite y+32) (negArgs y) = true := by cases y <;> decide +kernel
  have atCall : (negReady y s).pc = base+BitVec.ofNat 64 (negSite y).offset := by
    rw [setup.pc,pc,BitVec.add_assoc]
    cases y <;> rfl
  obtain ⟨seen,walk⟩ := fragment_replay checkedArgs pc loaded (setup.active.trans live)
  have linked := @replay_linked Image (imageAt base) .wrapper s (negReady y s) _ seen walk
    (checkStraightLine_permitted checkedArgs)
  have branch := dispatch_run atCall (setup.active.trans live) (linked.keeps_code loaded)
  rw [walk.decoded_events,neg_setup_events] at linked
  rw [setup.sp] at branch
  exact linked.append branch

theorem neg_entered_pc {base : Address} {y : Bool} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 (realSite y+32)) :
    (negEntered y s).pc = negateAt base := by
  have atCall : (negReady y s).pc = base+BitVec.ofNat 64 (negSite y).offset := by
    rw [(neg_arguments s y).1.pc,pc,BitVec.add_assoc]
    cases y <;> rfl
  exact (dispatch_pc atCall).trans (by cases y <;> rfl)

structure NegPointers (y : Bool) (s t : State) : Prop where
  input : t.readReg64 .x0 = s.sp+coordinateOffset y+48#64
  output : t.readReg64 .x1 = s.sp+240#64
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status

theorem neg_pointers (s : State) (y : Bool) : NegPointers y s (negEntered y s) := by
  have setup := neg_arguments s y
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (entered (negSite y) (negReady y s)).readReg64 .x0 = _
    rw [entered_register _ _ _ (by decide),setup.2.2,BitVec.add_assoc]
    cases y <;> rfl
  · exact (entered_register _ _ .x1 (by decide)).trans setup.2.1
  · exact (entered_sp _ _).trans setup.1.sp
  · exact (entered_mem _ _).trans setup.1.mem
  · exact (entered_active _ _).trans setup.1.active

theorem neg_ready {base : Address} (c : Invocation base) {s : State} {y : Bool} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s)
    (pc : s.pc = base+BitVec.ofNat 64 (realSite y+32))
    (live : s.status = .Running) (stack : s.sp = c.cpu.sp-384#64)
    (canonical : (readWords s.mem (s.sp+coordinateOffset y+48#64)).value < modulus)
    (constant : readWords s.mem (Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion (negateAt base)).base = Crypto.BlsFpNeg.modulusWords) :
    NegEntry base (negEntered y s) := by
  let t := negEntered y s
  have pointers : NegPointers y s t := neg_pointers s y
  have loaded := path.keeps_code (c.loaded .wrapper)
  have call := neg_entered pc live loaded
  have whole := path.append call
  have pcChild : t.pc = negateAt base := neg_entered_pc pc
  have dst : fieldRegion (t.readReg64 .x1) = temporaryImaginary c.cpu := by
    rw [pointers.output,stack,imaginary_shape]
    rfl
  have src : fieldRegion (t.readReg64 .x0) = coefficientArea c.cpu y true := by
    rw [pointers.input,stack,imaginary_operand_shape]
  refine ⟨pcChild,pointers.live.trans live,whole.keeps_code (c.loaded .negate),?_,?_⟩
  · rw [pointers.mem,pointers.input]
    exact canonical
  · refine neg_operands pcChild (src.symm ▸ coefficient_valid c y true) (dst.symm ▸ imaginary_valid c)
      c.negPoolValid ?_ ?_ ?_ ?_
    · intro p readable
      exact keeps_read whole p 1 (c.readStack p (scratch_inside c (coefficient_inside c y true (src ▸ readable))))
    · intro p writable
      exact keeps_write whole p 1 (c.writeStack p (scratch_inside c (imaginary_inside c (dst ▸ writable))))
    · intro p member
      exact keeps_read whole p 1 (c.readConstants p (.inr (.inr (.inr (.inr (.inr member))))))
    · rw [pointers.mem]
      exact constant

end Crypto.BlsPsi.ARM64
