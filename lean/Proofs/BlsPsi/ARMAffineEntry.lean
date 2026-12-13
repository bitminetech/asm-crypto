import Proofs.BlsPsi.ARMAffineConstants
import Proofs.BlsPsi.ARMArguments
import Proofs.BlsPsi.ARMDispatch
import Proofs.BlsPsi.ARMMaskedHead
import Proofs.BlsPsi2.ARMAffineStage

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def affineEntry (s : State) : State := entered .affine (affineReady (maskedState s))

def affineSetupEvents (pc sp : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,⟨pc+4#64,pc+8#64,sp,sp,[]⟩]

private theorem affine_setup_observations (s : State) :
    decodedEvents affineArgs s = affineSetupEvents s.pc s.sp := by
  simp [affineArgs, affineSetupEvents, decodedEvents, instructionObservation,dataAccesses,
   Crypto.ChaCha20.ARM64.execute, Crypto.Poly1305.ARM64.addImm,execInstWithSvc,execAddSubImm,evalAddSub,
   State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]

def affineEvents (base sp point : Address) : List InstructionObservation :=
  headMaskEvents base sp point ++
    (affineSetupEvents (base+128#64) (sp-384#64) ++ [dispatchEvent base (sp-384#64) .affine])

theorem affine_entry_linked {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (affineEvents base c.cpu.sp (c.cpu.readReg64 .x0)) (affineEntry c.cpu) := by
  let mid := maskedState c.cpu
  have mask := masked_head c
  have setup := (affine_arguments mid).1
  have first := masked_head_linked c
  have atSetup : mid.pc = base+128#64 := by rw [mask.pc,c.pc]
  have atDispatch : (affineReady mid).pc = base+BitVec.ofNat 64 Site.affine.offset := by
    rw [setup.pc,atSetup,BitVec.add_assoc]
    rfl
  have dec : checked 128 affineArgs = true := by decide +kernel
  obtain ⟨events,path⟩ := fragment_replay dec atSetup (first.keeps_code (c.loaded .wrapper))
    (setup.active.trans (mask.live.trans c.live))
  have link := @replay_linked Image (imageAt base) .wrapper mid (affineReady mid)
    affineArgs events path (checkStraightLine_permitted dec)
  have call := dispatch_run atDispatch (setup.active.trans (mask.live.trans c.live))
    (link.keeps_code (first.keeps_code (c.loaded .wrapper)))
  rw [path.decoded_events,affine_setup_observations,atSetup,mask.stack] at link
  rw [setup.sp,mask.stack] at call
  rw [c.pc] at first
  exact first.append (link.append call)

attribute [local irreducible] maskedState affineReady in
theorem affine_entry_permissions {base : Address} (c : Invocation base) : AffineEntry c (affineEntry c.cpu) := by
  let mid := maskedState c.cpu
  let ready := affineReady mid
  let s := affineEntry c.cpu
  have args := affine_arguments mid
  have mask := masked_head c
  have linked := affine_entry_linked c
  have site : ready.pc = base+BitVec.ofNat 64 Site.affine.offset := by
    rw [args.1.pc,mask.pc,c.pc,BitVec.add_assoc]
    rfl
  have stack : s.sp = c.cpu.sp-384#64 :=
    (entered_sp .affine ready).trans (args.1.sp.trans mask.stack)
  have memory : s.mem = (captured c.cpu).mem := by
    change (entered .affine ready).mem = _
    rw [entered_mem,args.1.mem,mask.memory,(capture_invocation c).memory]
  have inputs : s.readReg64 .x0 = (pointArea c.cpu).base := by
    change (entered .affine ready).readReg64 .x0 = _
    rw [entered_register _ _ _ (by decide),args.2.1,mask.point]
    rfl
  have output : s.readReg64 .x1 = (scratch c.cpu).base := by
    change (entered .affine ready).readReg64 .x1 = _
    rw [entered_register _ _ _ (by decide),args.2.2,mask.stack,scratch_shape]
    rfl
  have point : Affine.inputPoint s = BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base := by
    change BlsPsi2.readPoint s.mem (s.readReg64 .x0) = _
    rw [inputs,memory]
    apply BlsPsi2.ARM64.point_agree c.pointValid
    intro p inside
    exact head_outside c (fun savedByte => c.stackPoint p ⟨saved_inside c savedByte,inside⟩)
  have constants : AffineConstants c s.mem := by
    apply affine_constants c
    intro p inside
    rw [memory]
    exact head_outside c (fun savedByte =>
      c.noConstantWrite p (.inr (saved_inside c savedByte)) (.inr (.inr (.inl inside))))
  have aligned : s.sp &&& 15#64 = 0#64 := by
    rw [stack]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have close : s.sp.toNat + 384 = c.cpu.sp.toNat := by
    rw [stack]
    exact frame_base_end _ 384 (Nat.le_trans (by decide : 384 ≤ stackBytes) c.stackAvailable)
  refine {
    pc := dispatch_pc site, live := (entered_active .affine ready).trans (args.1.active.trans (mask.live.trans c.live)),
    stack := stack, alignedCode := ?_, alignedStack := by change (_ == _) = true; rw [aligned]; rfl,
    linkAligned := ?_, input := inputs, output := output, outputAligned := ?_, available := ?_,
    read := fun p h => keeps_read linked p 1 h, write := fun p h => keeps_write linked p 1 h,
    loaded := fun i => linked.keeps_code (c.loaded i), point := point,
    exponent := (congrArg Words.value constants.exp).trans c.affineExponent,
    one := (congrArg Words.value constants.one).trans c.affineOne,
    modulus := constants.modulus.trans c.affineModulus, inverse := constants.inverse.trans c.affineInverse,
    affineMulPoolValue := constants.affMul, affineMulPoolInverse := constants.affMulInv,
    affineInverseAddValue := constants.affAdd, affineInverseNegateValue := constants.affNeg,
    affineSquarePoolValue := constants.affSquare,
    square := (congrArg Crypto.Kzg.FrMul.pack constants.squares).trans c.affineSquare }
  · unfold affineAt childBase
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    decide
  · change ((entered .affine ready).readReg64 .lr).toNat % 4 = 0
    rw [entered_return,site,BitVec.add_assoc,BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    decide
  · have t := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at t
    change s.sp.toNat &&& (2^4-1) = 0 at t
    rw [Nat.and_two_pow_sub_one_eq_mod] at t
    rw [output,scratch_shape]
    change (c.cpu.sp-384#64).toNat % 8 = 0
    rw [← stack]
    change s.sp.toNat % 16 = 0 at t
    omega
  · have limit := c.stackAvailable
    change 1936 ≤ c.cpu.sp.toNat at limit
    change 1552 ≤ s.sp.toNat
    omega

end Crypto.BlsPsi.ARM64
