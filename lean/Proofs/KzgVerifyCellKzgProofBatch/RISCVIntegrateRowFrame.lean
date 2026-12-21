import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateRow

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Poly1305.RISCV64 (execute)

attribute [local irreducible] advance placed added multiplied init back entered

variable {log : Events} (r : InnerRun c l v p y es u i s log t)
include r

theorem InnerRun.keep : Arrays.Keep s t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,last,_,_,rfl⟩ := r.ran
  exact ((init_effect s).1.trans h.keep).trans last.effect.2.1

theorem InnerRun.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Accumulator.area l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q) :
    t.mem.cells q = s.mem.cells q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,last,_,_,rfl⟩ := r.ran
  refine (last.outside q free).trans ((h.outside q free away temp).trans ?_)
  rw [(init_effect s).2.1]

#print axioms InnerRun.keep
#print axioms InnerRun.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
