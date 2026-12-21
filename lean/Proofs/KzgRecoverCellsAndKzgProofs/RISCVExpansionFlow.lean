import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRootsFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVExpansionFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.BlsG2Uncompress.RISCV64 (TextImage)
open Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native (reversalFixed reversalImage)
open Crypto.KzgBitReversal (riscvInstructions)
open Transform (target)
def ReversalCode (ctx : Context) :=
  ∀ {s}, Rights ctx s →
    s.mem.canExec (target ctx.place .reverse) (Crypto.Keccak256.byteLength riscvInstructions + 2) = true

theorem roots {p : Transform.Phase} {first : Transform.First p ctx.place s}
    (accept : Contains child (Generating ctx)) (win : RootWindows ctx) (g : Rights ctx s)
    (roots : Transform.Natural first xs log t) : Serial ctx child s (xs ++ log) t := by
  have one := wrap (child := child) g roots.path
  exact join one (generate (p := p) accept win one.next first.call roots.body.path)

theorem reverse {second : Transform.Second ctx.place s}
    (accept : Contains child (Decoder ctx)) (rev : ReversalCode ctx) (g : Rights ctx s)
    (reverse : Transform.Reversal second xs log t) : Serial ctx child s (xs ++ log) t := by
  have three := wrap (child := child) g reverse.path
  rw [← second.machine] at three
  have image := TextImage.mk second.call.image (rev three.next)
  have path := reverse.body.path
  exact join three (.walk three.next (reversalFixed path)
    (.poly image reversalImage path) (fun env {_ _ _ _ _} run => accept env (.native run)))

#print axioms roots
#print axioms reverse
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
