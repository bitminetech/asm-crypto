import Proofs.Ed25519PublicKey.X86CallerPointRoundReference
import Proofs.Ed25519PublicKey.X86CallerPointLoopFrame
import Proofs.Ed25519PublicKey.X86ScalarBits

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (ExtendedPoint prefixPoint)
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte)
open Crypto.ARM64.Imported (address_delta)

private theorem pointBaseExterior (s : Cpu) (j : Nat) (fit : j < 128) :
    976 ≤ (s.regs.get .rsp + 256#64 + BitVec.ofNat 64 j - pointRoundStackFloor s).toNat := by
  have start : s.regs.get .rsp + 256#64 = pointRoundStackFloor s + BitVec.ofNat 64 976 := by
    rw [pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [start, BitVec.add_assoc, address_delta, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pointScalarExterior (s : Cpu) (ptr : s.regs.get .rbp = pointRoundStackFloor s + 1168#64)
    (j : Fin 32) : 976 ≤ (s.regs.get .rbp + BitVec.ofNat 64 j.val - pointRoundStackFloor s).toNat := by
  have fit := j.isLt
  rw [ptr, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 1168 = 1168#64 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

structure CallerPointLoopInputs (windows : Bool) (root : Val) (auth : Authority) (s : Cpu)
    (q : ExtendedPoint) (scalar : Nat) : Prop where
  entry : PointLoopStart (imageBase windows root .pointMul) s
  images : CallerRoundImages windows root auth s
  frame : PointRoundStack auth s
  scalarRead : FieldReadBytes auth (s.regs.get .rbp) 32
  coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s
  literal : PointCoefficientLiteral auth (imageBase windows root .pointAdd + 3840#64) s
  initial : accumulator s = prefixPoint q scalar 256 0
  point : (pointAt s (s.regs.get .rsp + 256#64)).point = q
  scalarPtr : s.regs.get .rbp = pointRoundStackFloor s + 1168#64
  scalarBytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 j.val) = scalarByte scalar j.val

private structure CallerPointReferenceStep (auth : Authority) (s : Cpu) (q : ExtendedPoint)
    (scalar n : Nat) : Prop where
  data : MulRoundData auth s q
  counter : (mulAdded s).regs.get .r12 = BitVec.ofNat 64 (255 - n)
  bit : scalarSelected (mulAdded s) = decide (scalar / 2 ^ (255 - n) % 2 = 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem callerPointReferenceStep {windows root auth incoming q scalar} (n : Nat) (fit : n < 256)
    (input : CallerPointLoopInputs windows root auth (mulEntered incoming) q scalar) :
    CallerPointReferenceStep auth (mulPrefix incoming n) q scalar n := by
  let s := mulPrefix incoming n
  let first := mulEntered incoming
  let i : Fin 256 := ⟨255 - n, by omega⟩
  let h := callerPointLoop_fromStart input.entry input.images input.frame input.scalarRead input.coeff n (by omega)
  have pc : s.rip = imageBase windows root .pointMul + 363#64 := by simpa only [if_pos fit] using h.rip
  have count : s.regs.get .r12 = BitVec.ofNat 64 i.val := by simpa only [if_pos fit] using h.counter
  have images := input.images.follow h.native
  have mem := input.frame.follow h.rsp
  have coeff := input.coeff.follow h.rsp
  have literal := input.literal.follow h.native
  have core := callerPointRound_cores i images mem h.live pc count coeff
  have samePoint : pointAt (mulDoubled s) (s.regs.get .rsp + 256#64) =
      pointAt first (s.regs.get .rsp + 256#64) := by
    apply pointAt_byteEquality
    intro j valid
    let p := s.regs.get .rsp + 256#64 + BitVec.ofNat 64 j
    have outside := pointBaseExterior s j valid
    have priorOutside : 976 ≤ (p - pointRoundStackFloor first).toNat := by
      rw [← show pointRoundStackFloor s = pointRoundStackFloor first from congrArg (· - 720#64) h.rsp]
      exact outside
    exact (callerPointDouble_keepsExterior images mem h.live pc p outside).trans
      (callerPointLoop_keepsExterior input.entry input.images input.frame input.scalarRead input.coeff
        n (by omega) p priorOutside)
  have point : (pointAt (mulDoubled s) ((mulDoubled s).regs.get .rsp + 256#64)).point = q := by
    rw [show (mulDoubled s).regs.get .rsp = s.regs.get .rsp from core.doubleCore.rsp, samePoint,
      show s.regs.get .rsp = first.regs.get .rsp from h.rsp]
    exact input.point
  have data := callerPointRound_data i images mem h.live pc count coeff literal point
  have scalarPtr : s.regs.get .rbp = pointRoundStackFloor s + 1168#64 := by
    rw [show s.regs.get .rbp = first.regs.get .rbp from h.scalar,
      show pointRoundStackFloor s = pointRoundStackFloor first from congrArg (· - 720#64) h.rsp]
    exact input.scalarPtr
  let j : Fin 32 := ⟨(255 - n) / 8, by omega⟩
  have value : (mulAdded s).mem.read ((mulAdded s).regs.get .rbp + BitVec.ofNat 64 j.val) =
      scalarByte scalar j.val := by
    rw [core.scalar]
    let p := s.regs.get .rbp + BitVec.ofNat 64 j.val
    have outside := pointScalarExterior s scalarPtr j
    have priorOutside : 976 ≤ (p - pointRoundStackFloor first).toNat := by
      rw [← show pointRoundStackFloor s = pointRoundStackFloor first from congrArg (· - 720#64) h.rsp]
      exact outside
    calc
      (mulAdded s).mem.read p = s.mem.read p :=
        callerPointCores_keepsExterior images mem h.live pc i count coeff p outside
      _ = first.mem.read p := callerPointLoop_keepsExterior input.entry input.images input.frame input.scalarRead
        input.coeff n (by omega) p priorOutside
      _ = scalarByte scalar j.val := by rw [show p = _ from congrArg (· + BitVec.ofNat 64 j.val) h.scalar]; exact input.scalarBytes j
  exact ⟨data, core.index, scalarSelected_round (mulAdded s) scalar n fit core.index value⟩

set_option maxRecDepth 8192 in
theorem callerPointLoop_reference {windows root auth incoming q scalar}
    (input : CallerPointLoopInputs windows root auth (mulEntered incoming) q scalar) :
    MulReferencePlacement auth incoming q scalar :=
  ⟨input.initial, fun n fit => (callerPointReferenceStep n fit input).data,
    fun n fit => (callerPointReferenceStep n fit input).counter,
    fun n fit => (callerPointReferenceStep n fit input).bit⟩

end Crypto.Ed25519.PublicKey.X86_64
