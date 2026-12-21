import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecoder

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (BorrowScope Address Authority)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.BlsXmd.RISCV64 (Plain)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)
variable {ctx : Context} {s t u w : CPU} {e f d : Log} {ops body : Events}
    {child : Extension ctx} {v : Input} {l : Layout} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Crypto.KzgCellIndices.RISCV64
open Crypto.RISCV64 (run Instruction CPU.advance CPU.put)
open Entrance.Blocks (ScreenPath invoked inspected)
open Crypto.BlsG2Uncompress.RISCV64 (PolyImage)

theorem indexCertificate : PolyImage instructions where
  valid := by decide +kernel
  decode := by
    intro m idx profile fits
    apply kzgcellindiceswrappedDecodeAtStarts m profile idx
    rw [← Option.some.inj kzgcellindiceswrappedDecodeStartsComplete]
    exact List.mem_range.mpr fits
  packed := by decide +kernel

@[local simp] private theorem regAfterPut
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : BitVec 5) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

private theorem finishedPlain (z : CPU) (code : Crypto.Reference.KzgCellIndices.Status) :
    Plain z (run (returnCode code) z) := by
  constructor <;> simp [returnCode,run,Instruction.step]

private theorem readPlain (z : CPU) : Plain z (run [readIndex,branchInvalid] z) := by
  constructor <;> simp [run,readIndex,branchInvalid,Instruction.step] <;> split <;> simp

private theorem advancePlain (z : CPU) : Plain z (run [advanceInput,decrement] z) := by
  constructor <;> simp [run,advanceInput,decrement,Instruction.step]

private theorem branchPlain (z : CPU) (imm : Addr) :
    Plain z (run [⟨.branch .ne 11 0 imm, 2⟩] z) := by
  simp only [run,List.foldl_cons,List.foldl_nil,Instruction.step]
  split <;> exact ⟨rfl,rfl⟩

private theorem nextPlain (z : CPU) : Plain z (run [advanceInput,decrement,branchRemaining] z) := by
  change Plain z (run ([advanceInput,decrement] ++ [branchRemaining]) z)
  rw [run_append]
  exact (advancePlain z).trans (branchPlain _ (-12))

private theorem countPlain (z : CPU) : Plain z (run [loadCount,entry] z) := by
  constructor <;> simp [run,loadCount,entry,Instruction.step] <;> split <;> simp

private theorem limitPlain (z : CPU) : Plain z (run [limit] z) := by
  constructor <;> simp [run,limit,Instruction.step]

attribute [local irreducible] run

private theorem scanPlain (xs : List Crypto.Reference.KzgCellIndices.IndexBytes) (z : CPU) :
    Plain z (run (scanCode xs) z) := by
  induction xs generalizing z with
  | nil => rw [scanCode]; exact finishedPlain z .ok
  | cons i xs ih =>
    rw [scanCode,run_append]
    refine (readPlain z).trans ?_
    split
    · rw [run_append]
      exact (nextPlain _).trans (ih _)
    · exact finishedPlain _ .cellIndex

theorem indexPlain (xs : List Crypto.Reference.KzgCellIndices.IndexBytes) (z : CPU) :
    Plain z (run (pointerCode xs) z) := by
  rw [pointerCode,invocationCode]
  split
  · change Plain z (run ([loadCount,entry] ++ returnCode .ok) z)
    rw [run_append]
    exact (countPlain z).trans (finishedPlain _ .ok)
  · change Plain z (run ([loadCount,entry] ++ ([limit] ++ scanCode xs)) z)
    rw [run_append,run_append]
    exact (countPlain z).trans ((limitPlain _).trans (scanPlain xs _))

def IndexImage (v : Input) (s : CPU) :=
  TextImage instructions (Crypto.Kzg.BatchImages.IndexCheck.RISCV64.target (.cell v) s.pc) s

theorem screen (accept : Contains child (Decoder ctx)) (g : Rights ctx s) (h : IndexImage v s)
    (p : ScreenPath ctx.place v s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases p with
  | early exit => exact .wrapper g exit
  | scan entry check resume =>
    have start : Flow ctx child _ _ _ := .wrapper g entry
    have image := TextImage.advance h (wrapper entry g.text).stable
    have fixed : Plain (invoked s v) (inspected s v) := indexPlain v.indices (invoked s v)
    have mid : Flow ctx child _ _ _ := .walk start.next fixed (.poly image indexCertificate check)
      (fun env {_ _ _ _ _} run => accept env (.native run))
    simpa only [nativeEvents,List.map_append] using
      (start.append mid).append (.wrapper mid.next resume)

#print axioms indexCertificate
#print axioms indexPlain
#print axioms screen
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
