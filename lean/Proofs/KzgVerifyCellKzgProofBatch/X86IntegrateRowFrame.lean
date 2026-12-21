import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateRow

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.ChaCha20.X86_64 (execute)

attribute [local irreducible] advance placed added multiplied init back entered

variable {log : Events} (r : InnerRun c l v p y es u i s log t) (d : Complete c l v p y es u i s)
include r d

theorem InnerRun.keep : Arrays.Keep s t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,last,_,_,rfl⟩ := r.ran
  exact ((init_effect s d.live).1.trans h.keep).trans last.effect.2.1

theorem InnerRun.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Accumulator.area l v).Contains q) (temp : ¬(Accumulator.temporary l v).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,last,_,_,rfl⟩ := r.ran
  refine (last.outside q free).trans ((h.outside q free away temp).trans ?_)
  rw [(init_effect s d.live).2.2.2,d.bank.sp,Crypto.X86_64.byteView_write64]
  exact d.bank.room.localWrite _ 96#64 _ (by decide) q free

#print axioms InnerRun.keep
#print axioms InnerRun.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
