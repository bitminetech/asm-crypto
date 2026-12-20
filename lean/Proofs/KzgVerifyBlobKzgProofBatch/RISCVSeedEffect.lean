import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCursor

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 800000
attribute [local irreducible] Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed.copies
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.BlsG1Neg (copied_words_memory)
open PointArgs (Path)

variable {ctx : Context} {r : Region} {n cap : Nat} {s t : CPU}

theorem Start.effect (h : Start ctx r n s) (ready : Ready r cap n) (pos : 0 < n) :
    (out s).pc = ctx.base + 644#64 ∧ (out s).reg 2 = s.reg 2 ∧
    Write r n 0 false s.mem (out s).mem Fr.one := by
  obtain ⟨a,b,_,_,m,_⟩ := selected s _ h.pc
  rw [h.dest] at b
  have copy := written (initial s)
  change (initial s).reg 29#5 = _ at a
  change (initial s).reg 30#5 = _ at b
  change (initial s).mem = _ at m
  rw [a,b,m,copied_words_memory 4 s.mem (literal ctx.base) (cell r n 0 false).base h.pool.valid (usable ready pos false).valid
    (h.pool.free ready pos)] at copy
  have pc := (h.cursor 4 (by decide)).1
  have stack := (h.cursor 4 (by decide)).2.2.2
  obtain ⟨ram,sp,last⟩ := reset_effect (copies (initial s) 4)
  change (copies (initial s) 4).pc = ctx.base + 640#64 at pc
  refine ⟨last.trans (by rw [pc,BitVec.add_assoc];rfl),sp.trans stack,h.pool.copy ready pos copy ?_⟩
  intro q hit
  change (execute reset (copies (initial s) 4)).mem.cells q = (copies (initial s) 4).mem.cells q
  rw [ram,stack]
  exact BlsPairingCheck.outside_store _ _ h.valid q (fun bad => h.away q ⟨bad,hit⟩)

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
