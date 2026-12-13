import Proofs.BlsPsi2.ARMAffineConstants
import Proofs.BlsPsi2.ARMZero
import Proofs.BlsPsi2.ARMCallSetup

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp6Neg (fp2_bytes_agree readFp6 gatherFp6)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def affineEntry (s : State) : State := childEntry .affine (maskedState s)

def affineEvents (base sp point : Address) : List InstructionObservation :=
  headMaskEvents base sp point ++ callEvents .affine base (sp-288#64)

theorem affine_setup_path {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (affineEvents base c.cpu.sp (c.cpu.readReg64 .x0))
      (affineEntry c.cpu) := by
  have head := masked_head_linked c
  have effect := masked_head c
  have place : (maskedState c.cpu).pc = base + BitVec.ofNat 64 (setupStart .affine) := by
    rw [effect.pc,c.pc]
    rfl
  have call := setup_linked .affine place (head.keeps_code (c.loaded .wrapper)) (effect.live.trans c.live)
  rw [effect.stack] at call
  rw [c.pc] at head
  exact head.append call

theorem point_agree {m n : Arm64.Memory} {point : Address} (fit : (stateArea point).Valid)
    (same : ∀ p, (stateArea point).Contains p → m.cells p = n.cells p) :
    Crypto.BlsPsi2.readPoint m point = Crypto.BlsPsi2.readPoint n point := by
  have coord (i : Fin 3) :
      Crypto.BlsFp6Neg.readFp2 m (coordinateArea point i).base =
        Crypto.BlsFp6Neg.readFp2 n (coordinateArea point i).base :=
    fp2_bytes_agree _ _ (coordinate_valid fit i) (fun p inCoord => same p (coordinate_inside fit i p inCoord))
  have all : readFp6 m point = readFp6 n point := by
    change gatherFp6 (fun i => Crypto.BlsFp6Neg.readFp2 m (coordinateArea point i).base) =
      gatherFp6 (fun i => Crypto.BlsFp6Neg.readFp2 n (coordinateArea point i).base)
    exact congrArg gatherFp6 (funext coord)
  unfold Crypto.BlsPsi2.readPoint
  rw [all]

attribute [local irreducible] maskedState atCall in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem affEntry_permissions {base : Address} (c : Invocation base) :
    AffineEntry c (affineEntry c.cpu) := by
  let mid := maskedState c.cpu
  let s := affineEntry c.cpu
  have linked := affine_setup_path c
  have masked := masked_head c
  have placed := setup_effect .affine mid
  have site : mid.pc = base+BitVec.ofNat 64 (setupStart .affine) := by rw [masked.pc,c.pc]; rfl
  have live : s.status = .Running :=
    (childLive .affine mid).trans (placed.live.trans (masked.live.trans c.live))
  have stack : s.sp = c.cpu.sp-288#64 :=
    (childStack .affine mid).trans (placed.stack.trans masked.stack)
  have inputs : s.readReg64 .x0 = (pointArea c.cpu).base := by
    rw [show s.readReg64 .x0 = (atCall .affine mid).readReg64 .x0 from childReg .affine mid 0#5 (by decide),
      show (atCall .affine mid).readReg64 .x0 = _ from placed.dst,masked.point]
    exact BitVec.add_zero _
  have outputs : s.readReg64 .x1 = (scratch c.cpu).base := by
    rw [show s.readReg64 .x1 = (atCall .affine mid).readReg64 .x1 from childReg .affine mid 1#5 (by decide),
      show (atCall .affine mid).readReg64 .x1 = _ from placed.src,masked.stack,scratch_shape]
    exact BitVec.add_zero _
  have memory : s.mem = (headState c.cpu).mem := by
    rw [show s.mem = (atCall .affine mid).mem from childMemory .affine mid,
      placed.memory,masked.memory,(head_effect c).memory]
  have entryPoint : Affine.inputPoint s = Crypto.BlsPsi2.readPoint c.cpu.mem (pointArea c.cpu).base := by
    change Crypto.BlsPsi2.readPoint s.mem (s.readReg64 .x0) = _
    rw [inputs,memory]
    apply point_agree c.pointValid
    intro p member
    exact head_outside c (fun hit => c.stackPoint p ⟨saved_inside c hit,member⟩)
  have consts : AffineConstants c s.mem := by
    apply affine_constants c
    intro p member
    rw [memory]
    exact head_outside c (fun hit => c.noConstantWrite p (.inr (saved_inside c hit)) (.inr (.inr (.inl member))))
  have aligned : s.sp &&& 15#64 = 0#64 := by
    rw [stack]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have close : s.sp.toNat + 288 = c.cpu.sp.toNat := by
    rw [stack]
    exact frame_base_end _ 288 (Nat.le_trans (by decide : 288 ≤ stackBytes) c.stackAvailable)
  refine {
    pc := entered_pc .affine site, live := live, stack := stack,
    alignedCode := ?_, alignedStack := by change (_ == _) = true; rw [aligned]; rfl,
    linkAligned := ?_, input := inputs, output := outputs, outputAligned := ?_, available := ?_,
    read := fun p h => keeps_read linked p 1 h, write := fun p h => keeps_write linked p 1 h,
    loaded := fun i => linked.keeps_code (c.loaded i), point := entryPoint,
    exponent := (congrArg Words.value consts.exp).trans c.affineExponent,
    one := (congrArg Words.value consts.one).trans c.affineOne,
    modulus := consts.modulus.trans c.affineModulus, inverse := consts.inverse.trans c.affineInverse,
    affineMulPoolValue := consts.affMul, affineMulPoolInverse := consts.affMulInv,
    affineInverseAddValue := consts.affAdd, affineInverseNegateValue := consts.affNeg,
    affineSquarePoolValue := consts.affSquare,
    square := (congrArg Crypto.Kzg.FrMul.pack consts.squares).trans c.affineSquare
  }
  · unfold affineAt childBase
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    decide
  · have link : s.readReg64 .lr = base+136#64 := by
      rw [show s.readReg64 .lr = (atCall .affine mid).pc+4#64 from childLink .affine mid,
        call_site .affine site,BitVec.add_assoc]
      rfl
    rw [link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    decide
  · have t := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at t
    change s.sp.toNat &&& (2^4-1) = 0 at t
    rw [Nat.and_two_pow_sub_one_eq_mod] at t
    rw [outputs,scratch_shape]
    change (c.cpu.sp-288#64).toNat % 8 = 0
    rw [← stack]
    change s.sp.toNat % 16 = 0 at t
    omega
  · have limit := c.stackAvailable
    change 1840 ≤ c.cpu.sp.toNat at limit
    change 1552 ≤ s.sp.toNat
    omega

end Crypto.BlsPsi2.ARM64
