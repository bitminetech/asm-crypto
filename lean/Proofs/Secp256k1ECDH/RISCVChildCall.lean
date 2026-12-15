import Proofs.Secp256k1ECDH.RISCVSetupGrants

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)
open Crypto.HMACSHA256 (regionSlice)

set_option maxRecDepth 17500
set_option maxHeartbeats 650000

def mulEntered (s : CPU) [Prefix s] := execute (mulArguments ++ [callMul]) (mulPrepared s)

theorem mul_entered {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    MulEntry base (mulPrepared s) (mulEntered s) := enter_mul (prepared_pc c yes)

theorem mul_call_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    Replay (imagesAt base) (mulPrepared s) (observations (mulArguments ++ [callMul]) (mulPrepared s))
      (mulEntered s) := by
  have front := ((entry_replay c).append (gate_replay c)).append (setup_replay c yes)
  have own : DataGrants (mulArguments ++ [callMul]) (mulPrepared s) := ⟨rfl, rfl, rfl, rfl, trivial⟩
  change Replay (imagesAt base) (mulPrepared s) _ (execute (mulArguments ++ [callMul]) (mulPrepared s))
  exact fragment_replay (child_edges_checked base).1 (prepared_pc c yes)
    (front.keeps_code c.loaded) (front.keeps_exec (c.executable .main)) own

theorem mulCallRegions {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    PointMul.RISCV64.frame (mulEntered s) = regionSlice (frame s) 0 992 ∧
    PointMul.RISCV64.exponent (mulEntered s) = regionSlice (frame s) 992 32 ∧
    PointMul.RISCV64.input (mulEntered s) = regionSlice (frame s) 1024 96 ∧
    PointMul.RISCV64.output (mulEntered s) = regionSlice (frame s) 1120 96 := by
  have child := mul_entered c yes
  have stack := prepared_stack c yes
  have savedStack : (mulEntered s).reg 2#5 = s.reg 2#5 - 400#64 := child.stack.trans stack
  refine ⟨mul_frame_slice savedStack, ?_, ?_, ?_⟩
  · unfold PointMul.RISCV64.exponent
    have scalar := local_base stack 0
    rw [BitVec.add_zero] at scalar
    exact congrArg (fun p => (⟨p, 32⟩ : Crypto.Baseline.Region)) (child.scalar.trans scalar.symm)
  · unfold PointMul.RISCV64.input
    exact congrArg (fun p => (⟨p, 96⟩ : Crypto.Baseline.Region)) (child.generator.trans (local_base stack 32).symm)
  · unfold PointMul.RISCV64.output
    exact congrArg (fun p => (⟨p, 96⟩ : Crypto.Baseline.Region)) (child.output.trans (local_base stack 128).symm)

end Crypto.Secp256k1.ECDH.RISCV64
