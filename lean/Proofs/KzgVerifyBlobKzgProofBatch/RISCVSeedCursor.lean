import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedCopy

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

def initial (s : CPU) := execute selectOps s
def out (s : CPU) := execute reset (copies (initial s) 4)
def cycleLog (s : CPU) : Nat → Events
  | 0 => []
  | j+1 => cycleLog s j ++ observations (cycleOps.map core) (copies s j)
def events (s : CPU) := observations (selectOps.map core) s ++ cycleLog (initial s) 4 ++
  observations (reset.map core) (copies (initial s) 4)

structure Start (ctx : Context) (r : Region) (n : Nat) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  pc : s.pc = ctx.base + 604#64
  image : Placed.Installed ctx.profile ctx.base s
  code : CodeGrants (Calls.bytes ctx.profile) ctx.base s
  dest : s.mem.read64 (s.reg 2) = (cell r n 0 false).base
  pool : Literal s.mem (literal ctx.base) r
  valid : (⟨s.reg 2 + 40#64,8⟩ : Region).Valid
  away : (⟨s.reg 2 + 40#64,8⟩ : Region).Disjoint r
  front : DataGrants (selectOps.map core) s
  middle : ∀ i < 4, DataGrants (cycleOps.map core) (copies (initial s) i)
  last : DataGrants (reset.map core) (copies (initial s) 4)

variable {ctx : Context} {r : Region} {n cap : Nat} {s t : CPU}



theorem Start.cursor (h : Start ctx r n s) (i : Nat) (le : i ≤ 4) :
    let u := copies (initial s) i
    u.pc = ctx.base + (if i = 4 then 640#64 else 622#64) ∧
    u.reg 29 = literal ctx.base + BitVec.ofNat 64 (8 * i) ∧
    u.reg 30 = (cell r n 0 false).base + BitVec.ofNat 64 (8 * i) ∧ u.reg 2 = s.reg 2 := by
  obtain ⟨a,b,c,pc,_,sp⟩ := selected s _ h.pc
  obtain ⟨pos,src,dst,stk⟩ := advance (initial s) i c le
  unfold initial at *
  rw [h.dest] at b
  refine ⟨?_,src.trans (congrArg (· + _) a),dst.trans (congrArg (· + _) b),stk.trans sp⟩
  rw [pos,pc,BitVec.add_assoc]
  split <;> rfl

#print axioms Start.cursor
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
