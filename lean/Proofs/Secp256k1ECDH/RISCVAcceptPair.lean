import Proofs.Secp256k1ECDH.RISCVAcceptTrace
import Proofs.Secp256k1PointMul.RISCVPublic
import Proofs.Secp256k1PointAffine.RISCVWrapperTrace

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode)

set_option maxRecDepth 24000
set_option maxHeartbeats 3100000

private theorem mul_public_input {base : Addr} {s t : CPU} [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t)
    (same : SamePublic s t) (yes : valid (inputValue s) = true) (also : valid (inputValue t) = true) :
    PointMul.RISCV64.PublicInput (mulEntered s) (mulEntered t) := by
  have a := mul_entered c yes
  have b := mul_entered d also
  have sp : (mulPrepared s).reg 2#5 = (mulPrepared t).reg 2#5 :=
    (prepared_stack c yes).trans ((congrArg (· - 400#64) same.stack).trans (prepared_stack d also).symm)
  exact ⟨a.stack.trans (sp.trans b.stack.symm),
    a.generator.trans ((congrArg (· + 32#64) sp).trans b.generator.symm),
    a.scalar.trans (sp.trans b.scalar.symm),
    a.output.trans ((congrArg (· + 128#64) sp).trans b.output.symm), a.link.trans b.link.symm⟩

private theorem affine_public_input {base : Addr} {s t a b : CPU} {p q : PointMul.Point}
    [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t) (same : SamePublic s t)
    (yes : valid (inputValue s) = true) (also : valid (inputValue t) = true)
    (r : PointMul.RISCV64.Result (mulEntered s) a p) (w : PointMul.RISCV64.Result (mulEntered t) b q) :
    PointAffine.RISCV64.SameEntry (affineEntered a) (affineEntered b) := by
  have first := enter_affine (mul_return_pc c yes r)
  have second := enter_affine (mul_return_pc d also w)
  have sp : a.reg 2#5 = b.reg 2#5 := (mul_return_stack c yes r).trans
    ((congrArg (· - 400#64) same.stack).trans (mul_return_stack d also w).symm)
  exact ⟨first.pc.trans second.pc.symm, first.stack.trans (sp.trans second.stack.symm),
    first.output.trans ((congrArg (· + 224#64) sp).trans second.output.symm),
    first.point.trans ((congrArg (· + 128#64) sp).trans second.point.symm), first.link.trans second.link.symm⟩

theorem accepted_pair {base : Addr} {s t : CPU} [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t)
    (same : SamePublic s t) (yes : valid (inputValue s) = true)
    (paddingS : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true)
    (paddingT : ∀ r : PointAffine.RISCV64.PowerImage,
      t.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ a b events, Replay (imagesAt base) s events a ∧ Replay (imagesAt base) t events b ∧
      Accepted s a (acceptedPair s) ∧ Accepted t b (acceptedPair t) := by
  have also : valid (inputValue t) = true := same.acceptance.symm.trans yes
  have mulPublic := mul_public_input c d same yes also
  obtain ⟨mS, mT, mEvents, mLeft, mRight, mResultS, mResultT⟩ :=
    PointMul.RISCV64.execute_pair (mul_child_invocation c yes) (mul_child_invocation d also) (peerPoint s) (peerPoint t)
      (mul_uses_peer c yes) (mul_uses_peer d also) mulPublic
  rw [mul_uses_scalar c yes] at mResultS
  rw [mul_uses_scalar d also] at mResultT
  have mulTrace := mul_path_public c d same yes
  have throughMulS := (mul_path c yes).append (embed_mul mLeft)
  have throughMulT := (mul_path d also).append (embed_mul mRight)
  have pS := mul_return_pc c yes mResultS
  have pT := mul_return_pc d also mResultT
  have callTrace := accepted_affine_edge_public pS pT
  have edgeS := affine_call_replay c throughMulS pS
  have edgeT := affine_call_replay d throughMulT pT
  have aiS := affine_child_invocation c yes throughMulS mResultS paddingS
  have aiT := affine_child_invocation d also throughMulT mResultT paddingT
  obtain ⟨aS, aT, aEvents, aLeft, aRight, aResultS, aResultT⟩ :=
    aiS.execute_pair aiT (affine_public_input c d same yes also mResultS mResultT)
  have left := (throughMulS.append edgeS).append (embed_affine aLeft)
  have right := (throughMulT.append edgeT).append (embed_affine aRight)
  have readyS : AffineReady base s aS (acceptedPair s) := affine_ready c yes mResultS aiS aResultS
  have readyT : AffineReady base t aT (acceptedPair t) := affine_ready d also mResultT aiT aResultT
  have serialTrace := accepted_output_public readyS readyT same
  have serializedS := left.append (serialize_replay c readyS left)
  have serializedT := right.append (serialize_replay d readyT right)
  have exitTrace := accepted_return_public (serialize_result c readyS) (serialize_result d readyT) same
  have endsS := serializedS.append (accepted_restore_replay c readyS serializedS)
  have endsT := serializedT.append (accepted_restore_replay d readyT serializedT)
  rw [← mulTrace, ← callTrace, ← serialTrace, ← exitTrace] at endsT
  exact ⟨_, _, _, endsS, endsT, accepted_return c readyS, accepted_return d readyT⟩

#print axioms accepted_pair

end Crypto.Secp256k1.ECDH.RISCV64
