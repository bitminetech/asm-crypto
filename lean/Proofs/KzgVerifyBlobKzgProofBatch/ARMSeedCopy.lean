import Proofs.KzgVerifyBlobKzgProofBatch.WeightSeed
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.FrInverse.ARM64 (copyAt)
open Crypto.Kzg.BatchInverse.ARM64 (copied_effect)

def out (s : State) := runDecoded ops s

structure Start (ctx : Context) (r : Region) (n : Nat) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  pc : s.pc = ctx.base + 592#64
  live : s.status = .Running
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  dest : s.readReg64 .x27 = (cell r n 0 false).base
  pool : Literal s.mem (literal ctx.base) r
  reads : ReadBlock s.mem (literal ctx.base)
  writes : WriteBlock s.mem (cell r n 0 false).base

variable {ctx : Context} {r : Region} {n cap : Nat} {s t : State}

theorem Start.effect (h : Start ctx r n s) (ready : Ready r cap n) (pos : 0 < n) :
    (out s).pc = ctx.base + 624#64 ∧ (out s).sp = s.sp ∧ (out s).status = .Running ∧
    (out s).readReg64 .x26 = 1#64 ∧ Write r n 0 false s.mem (out s).mem Fr.one := by
  let u := runDecoded selectOps s
  let v := runDecoded (copyAt 0 ++ copyAt 16) u
  obtain ⟨a,b,pc,mem,sp,live⟩ := selected s _ h.pc
  rw [h.dest] at b
  have ok := (usable ready pos false).valid
  have c := copied_effect u (by unfold u;rw [a];exact h.pool.valid)
    (by unfold u;rw [b];exact ok) (by unfold u;rw [a,b];exact h.pool.free ready pos)
    (by unfold u;rw [mem,a];exact h.reads) (by unfold u;rw [mem,b];exact h.writes)
  have finish : out s = (v.writeReg64 .x26 1#64).advancePC := by
    rw [out,ops,run_append,run_append,reset_effect]
  rw [finish]
  refine ⟨?_,c.stack.trans sp,c.live.trans (live.trans h.live),?_,?_⟩
  · change (runDecoded _ u).pc + 4#64 = _
    rw [c.pc,show u.pc = _ from pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  · change Write r n 0 false s.mem (runDecoded _ u).mem Fr.one
    rw [c.memory]
    unfold u
    rw [a,b,mem]
    exact h.pool.seed ready pos (BatchInverse.stored_limbs _ _ ok rfl (readLimbs s.mem _))
      (fun _ _ => rfl)

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
