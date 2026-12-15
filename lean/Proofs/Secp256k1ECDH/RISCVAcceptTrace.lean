import Proofs.Secp256k1ECDH.RISCVRejectTrace
import Proofs.Secp256k1ECDH.RISCVAcceptReplay
import Proofs.X25519Invert.RISCV64Public

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append execute projectAll public_fragment)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.Secp256k1.PointMul.RISCV64 (dataEvents restore_public restoreCode)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

private theorem same_two {s t : CPU} {a b : Reg}
    (pc : s.pc = t.pc) (sameA : s.reg a = t.reg a) (sameB : s.reg b = t.reg b) :
    PublicFlow [a,b] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact sameA
  · exact sameB

theorem accepted_setup_public {base : Addr} {s t : CPU} [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t)
    (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    observations setupMul (tested s) = observations setupMul (tested t) := by
  have yesT := h.acceptance.symm.trans yes
  have pc := (accepted_pc c yes).trans (accepted_pc d yesT).symm
  have stack : (tested s).reg 2#5 = (tested t).reg 2#5 :=
    ((native_gate c).stack.trans (enter_native c).sp).trans ((congrArg (· - 400#64) h.stack).trans
      ((native_gate d).stack.trans (enter_native d).sp).symm)
  have same : PublicFlow [2#5] (tested s) (tested t) := ⟨pc, by
    intro r hit
    rw [List.mem_singleton] at hit
    exact hit.symm ▸ stack⟩
  have phase {a b : CPU} {ops : List Op} {known : List Reg} (flow : PublicFlow known a b)
      (check : ((projectAll ops).bind fun insns => publicPath insns known).isSome = true) :
      observations ops a = observations ops b := by
    obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
    exact (public_fragment flow cert).1
  exact phase same (by decide +kernel)

theorem accepted_mul_edge_public {base : Addr} {s t : CPU}
    [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t) (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    observations (mulArguments ++ [callMul]) (mulPrepared s) =
    observations (mulArguments ++ [callMul]) (mulPrepared t) := by
  have yesT := h.acceptance.symm.trans yes
  have pc := (prepared_pc c yes).trans (prepared_pc d yesT).symm
  have noData : dataEvents (mulArguments ++ [callMul]) (mulPrepared s) =
      dataEvents (mulArguments ++ [callMul]) (mulPrepared t) := by
    change ([] : List Access) = []
    rfl
  exact fragment_public (child_edges_checked 0).1 pc noData

theorem accepted_affine_edge_public {base : Addr} {s t : CPU}
    (a : s.pc = base + 460#64) (b : t.pc = base + 460#64) :
    observations (affineArguments ++ [callAffine]) s = observations (affineArguments ++ [callAffine]) t := by
  have noData : dataEvents (affineArguments ++ [callAffine]) s = dataEvents (affineArguments ++ [callAffine]) t := by
    change ([] : List Access) = []
    rfl
  exact fragment_public (child_edges_checked 0).2 (a.trans b.symm) noData

theorem accepted_output_public {base : Addr} {s t a b : CPU} {x y : Nat × Nat} [Prefix s] [Prefix t]
    (first : AffineReady base s a x) (second : AffineReady base t b y) (same : SamePublic s t) :
    observations successCode a = observations successCode b := by
  have pc := first.pc.trans second.pc.symm
  have sp := first.sp.trans ((congrArg (· - 400#64) same.stack).trans second.sp.symm)
  have ptr := first.pointer.trans (same.output.trans second.pointer.symm)
  have flow : PublicFlow [2#5, 18#5] a b := same_two pc sp ptr
  have check : ((projectAll successCode).bind fun insns => publicPath insns [2#5, 18#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
  exact (public_fragment flow cert).1

theorem accepted_return_public {base : Addr} {s t a b : CPU} {x y : Nat × Nat} [Prefix s] [Prefix t]
    (first : Serialized base s a x) (second : Serialized base t b y) (same : SamePublic s t) :
    observations restoreCode a = observations restoreCode b :=
  restore_public (first.pc.trans second.pc.symm)
    (first.stack.trans ((congrArg (· - 400#64) same.stack).trans second.stack.symm))

theorem mul_path_public {base : Addr} {s t : CPU} [Prefix s] (c : Invocation base s) [Prefix t] (d : Invocation base t)
    (h : SamePublic s t) (yes : valid (inputValue s) = true) :
    (((prefixEvents s ++ observations gate (entered s)) ++ observations setupMul (tested s)) ++
      observations (mulArguments ++ [callMul]) (mulPrepared s)) =
    (((prefixEvents t ++ observations gate (entered t)) ++ observations setupMul (tested t)) ++
      observations (mulArguments ++ [callMul]) (mulPrepared t)) := by
  have pc := (enter_native c).pc.trans ((congrArg (· + 342#64) h.pc).trans (enter_native d).pc.symm)
  rw [h.start, gate_public pc, accepted_setup_public c d h yes, accepted_mul_edge_public c d h yes]

end Crypto.Secp256k1.ECDH.RISCV64
