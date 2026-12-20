import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointStage
import Proofs.KzgVerifyBlobKzgProofBatch.CallerEffect

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsKeyValidatePoint.RISCV64 (callerInput callerOutput)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : CPU}

open Crypto.KzgValidateG1.RISCV64 (scopeAt Execution)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed keyAfter key_outside)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (resumed result)


open EthLib.Cryptography.Kzg (Bytes48)

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsMillerLoop (Stack)

variable {l : Caller.Layout} {v : Input} {k : Stack} {args body}

theorem Stage.outside (run : Stage r p base s args body u)
    (q : Address) (away : ¬(stackRegion (s.reg 2) 2880).Contains q)
    (out : ¬r.output.Contains q) :
    u.mem.cells q = s.mem.cells q := by
  cases run with
  | call start valid actual site inc live path =>
    obtain ⟨_,entry,stack,mem⟩ := start.enter
    obtain ⟨_,targetEntry,_,_⟩ := actual.enter
    have eq := Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.reg live.agree 2
    refine Eq.trans (key_outside _ _ q ?_) (by rw [mem])
    rintro (work|dst)
    · apply away
      rw [← stack,← eq]
      exact work
    · rw [targetEntry.destination] at dst
      exact out dst

theorem Stage.effect (run : Stage r p base s args body u)
    (space : Caller.Space l v k) (valid : r.Valid)
    (scratch : r.scratch = l.scratch v) (fits : 2880 ≤ k.depth)
    (stack : s.reg 2 = k.child) :
    Caller.Effect l v k s.mem u.mem := by
  have area := valid.buffer
  rw [scratch] at area
  apply space.slot fits area
  intro q away _slot out
  apply run.outside q
  · rw [stack]
    exact away
  · unfold PointRow.output
    rw [scratch]
    exact out

#print axioms Stage.outside
#print axioms Stage.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validate
