import Proofs.Ed25519PublicKey.X86CallerPointInitialReference
import Proofs.Ed25519PublicKey.X86ReboundPointAdmission

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (basePoint pruneScalar scalarMul)
open Crypto.Ed25519.PublicKey.RISCV64 (scalarByte scalarByte_pruned)
open Crypto.Reference.SHA512Block (hashSeed)

structure ReboundPointReference (windows : Bool) (base : Val) (auth : Authority) (root expanded : Cpu)
    (seed : Vector UInt8 32) : Prop where
  full : CallerPointMulProof windows base auth (pointCallEntry expanded)
  math : MulReferencePlacement auth (pointCallEntry expanded) basePoint (pruneScalar (hashSeed seed))
  scalarAddress : ∀ j < 256, (mulAdded (mulPrefix (pointCallEntry expanded) j)).regs.get .rbp =
    root.regs.get .rsp - 248#64
  reference : (pointAt (mulReturned (pointCallEntry expanded)) (root.regs.get .rsp - 184#64)).point =
    scalarMul basePoint 256 (pruneScalar (hashSeed seed))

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
set_option maxHeartbeats 6000000 in
theorem reboundPoint_reference {windows base auth root expanded seed events}
    (memory : PointMulCallerMemory windows base auth (pointCallEntry expanded))
    (dispatch : PointCallResult base root expanded seed)
    (path : Replay windows base auth root events (pointCallEntry expanded))
    (table : BasePointLoaded root (base + 7352#64))
    (readOnly : ∀ j < 128, ¬auth.writable (base + 7352#64 + BitVec.ofNat 64 j))
    (coeff : PointCoefficientLiteral auth (imageBase windows base .pointAdd + 3840#64) root) :
    ReboundPointReference windows base auth root expanded seed := by
  let called := pointCallEntry expanded
  have literal : BasePointLoaded called (called.regs.get .rdx) := by
    rw [show called.regs.get .rdx = _ from dispatch.table]
    intro i fit
    exact (path.keepsReadOnly _ (readOnly i fit)).trans (table i fit)
  have readonly : ∀ j < 128, ¬auth.writable (called.regs.get .rdx + BitVec.ofNat 64 j) := by
    intro j fit
    rw [show called.regs.get .rdx = _ from dispatch.table]
    exact readOnly j fit
  have coefficient : PointCoefficientLiteral auth (imageBase windows base .pointAdd + 3840#64) called := by
    refine ⟨?_, coeff.readonly⟩
    exact (fieldAt_agrees _ _ _ (fun j => congrArg (fun byte : BitVec 8 => some (none, byte)) (path.keepsReadOnly _ (coeff.readonly j)))).trans coeff.field
  have ptr : called.regs.get .rsi = called.regs.get .rsp + 8#64 := by
    rw [show called.regs.get .rsi = _ from dispatch.scalar, show called.regs.get .rsp = _ from dispatch.stack,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bytes (j : Fin 32) : called.mem.read (called.regs.get .rsi + BitVec.ofNat 64 j.val) =
      scalarByte (pruneScalar (hashSeed seed)) j.val := by
    rw [show called.regs.get .rsi = _ from dispatch.scalar]
    exact (dispatch.bytes j).trans (scalarByte_pruned (hashSeed seed) j)
  have initial := callerPointInitial_reference memory literal readonly coefficient ptr bytes
  have content := callerPointLoop_reference initial
  have proof := callerPointMul_fromMemory memory
  have result := mulReturned_reference proof.placement content proof.mathReturn
  have contentResult : (pointAt (mulReturned called) (root.regs.get .rsp - 184#64)).point =
      scalarMul basePoint 256 (pruneScalar (hashSeed seed)) :=
    (congrArg (fun p => (pointAt (mulReturned called) p).point) dispatch.output.symm).trans result
  exact ⟨proof, content, fun n fit => (pointLoopScalarAddress initial
    (callerPointEntry_frame called dispatch.live) n fit).trans dispatch.scalar, contentResult⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
