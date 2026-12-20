import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedEffect
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedTrace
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

theorem Start.path (h : Start ctx r n s) (i : Nat) (le : i ≤ 4) :
    Path ctx.profile ctx.base s (observations (selectOps.map core) s ++ cycleLog (initial s) i)
      (copies (initial s) i) := by
  induction i with
  | zero =>
    rw [cycleLog,List.append_nil,copies]
    exact Placed.fragment_replay (placed h.profile).1 h.pc h.image h.code h.front
  | succ i ih =>
    have path := ih (by omega)
    obtain ⟨code,exec⟩ := Placed.keeps_code path h.image h.code
    have pc := (h.cursor i (by omega)).1
    rw [if_neg (by omega)] at pc
    have part := Placed.fragment_replay (placed h.profile).2.1 pc code exec (h.middle i (by omega))
    rw [cycleLog,← List.append_assoc,copies,← step]
    exact path.append part

theorem Start.run (h : Start ctx r n s) : Path ctx.profile ctx.base s (events s) (out s) := by
  have path := h.path 4 (by decide)
  obtain ⟨code,exec⟩ := Placed.keeps_code path h.image h.code
  have last := Placed.fragment_replay (placed h.profile).2.2 (h.cursor 4 (by decide)).1 code exec h.last
  exact path.append last


#print axioms Start.path
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
