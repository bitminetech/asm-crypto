import Proofs.Ed25519PublicKey.X86CallerPointInitialReference
import Proofs.Ed25519PublicKey.X86PublicKeyReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte scalarByte_pruned)
open Crypto.Reference.SHA512Block (hashSeed)

structure PublicPointLiterals (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  table : BasePointLoaded s (base + 7352#64)
  readOnly : ∀ j < 128, ¬auth.writable (base + 7352#64 + BitVec.ofNat 64 j)
  coefficient : PointCoefficientLiteral auth (imageBase windows base .pointAdd + 3840#64) s

structure CallerPublicPointResult (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  full : CallerPointMulProof windows base auth (publicMultiplyEntry windows s)
  math : MulReferencePlacement auth (publicMultiplyEntry windows s) basePoint (signingScalar seed)
  scalarAddress : ∀ j < 256, (mulAdded (mulPrefix (publicMultiplyEntry windows s) j)).regs.get .rbp =
    s.regs.get .rsp - 248#64
  reference : (pointAt (publicMultiplied windows s) (s.regs.get .rsp - 184#64)).point =
    scalarMul basePoint 256 (signingScalar seed)

set_option maxRecDepth 8192 in
private theorem pointLoopScalarAddress {windows root auth called q scalar}
    (params : CallerPointLoopInputs windows root auth (mulEntered called) q scalar)
    (frame : CallerPointEntryFrame called) (j : Nat) (fit : j < 256) :
    (mulAdded (mulPrefix called j)).regs.get .rbp = called.regs.get .rsi := by
  let prefixState := mulPrefix called j
  let first := mulEntered called
  have ran :=  callerPointLoop_fromStart params.entry params.images params.frame params.scalarRead params.coeff j (by omega)
  let i : Fin 256 := ⟨255 - j, by omega⟩
  have pc : prefixState.rip = imageBase windows root .pointMul + 363#64 := by
    simpa only [if_pos fit] using ran.rip
  have count : prefixState.regs.get .r12 = BitVec.ofNat 64 i.val := by
    simpa only [if_pos fit] using ran.counter
  have cores := callerPointRound_cores i (params.images.follow ran.native) (params.frame.follow ran.rsp)
    ran.live pc count (params.coeff.follow ran.rsp)
  exact cores.scalar.trans (ran.scalar.trans frame.scalar)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem callerPublicPoint_reference {windows base auth s seed}
    (memory : PointMulCallerMemory windows base auth (publicMultiplyEntry windows s))
    (bindings : PublicPointLiterals windows base auth s)
    (dispatch : CallerPointDispatch windows base auth s)
    (expanded : CallerExpandResult windows base auth s seed) :
    CallerPublicPointResult windows base auth s seed := by
  let called := publicMultiplyEntry windows s
  have literal : BasePointLoaded called (called.regs.get .rdx) := by
    rw [show called.regs.get .rdx = _ from dispatch.table]
    exact bindings.table.follow bindings.readOnly dispatch.path
  have readonly : ∀ j < 128, ¬auth.writable (called.regs.get .rdx + BitVec.ofNat 64 j) := by
    intro j fit
    rw [show called.regs.get .rdx = _ from dispatch.table]
    exact bindings.readOnly j fit
  have coefficient := bindings.coefficient.follow dispatch.path
  have ptr : called.regs.get .rsi = called.regs.get .rsp + 8#64 := by
    rw [show called.regs.get .rsi = _ from dispatch.scalar, show called.regs.get .rsp = _ from dispatch.stack,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bytes (j : Fin 32) : called.mem.read (called.regs.get .rsi + BitVec.ofNat 64 j.val) =
      scalarByte (signingScalar seed) j.val := by
    rw [show called.regs.get .rsi = _ from dispatch.scalar]
    exact (dispatch.scalarMemory j).trans ((expanded.scalar j).trans (scalarByte_pruned (hashSeed seed) j))
  have initial := callerPointInitial_reference memory literal readonly coefficient ptr bytes
  have content := callerPointLoop_reference initial
  have proof := callerPointMul_fromMemory memory
  have result := mulReturned_reference proof.placement content proof.mathReturn
  have contentResult : (pointAt (mulReturned called) (s.regs.get .rsp - 184#64)).point =
      scalarMul basePoint 256 (signingScalar seed) := (show called.regs.get .rdi = s.regs.get .rsp - 184#64 from dispatch.output) ▸ result
  exact ⟨proof, content, fun n fit => (pointLoopScalarAddress initial
    (callerPointEntry_frame called dispatch.live) n fit).trans dispatch.scalar, contentResult⟩

end Crypto.Ed25519.PublicKey.X86_64
