import Proofs.KzgVerifyCellKzgProofBatch.RISCVDecoder
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationVisit
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerFlow
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumLoop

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

open Entrance
open EthLib.Cryptography.Bls (Fr)
variable {a : Values} {poly : Array CosetEvals} {i : Nat}
open private Crypto.Kzg.FrAdd.RISCV64.preserves_registers Crypto.Kzg.FrAdd.RISCV64.clobbers from Proofs.KzgFrAdd.RISCVEqual
open Crypto.Kzg.FrAdd.RISCV64 (preserves_registers sail_image)
local notation "AddOut" => Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrAdd.RISCV64.code

theorem addition {base : Addr} {c : Crypto.Kzg.FrAdd.RISCV64.Invocation base}
    (accept : Contains child (Decoder ctx)) (g : Rights ctx s) (eq : c.cpu = s)
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.Kzg.FrAdd.riscvInstructions base s ops (AddOut s)) :
    Flow ctx child s (nativeEvents ops) (AddOut s) := by
  subst s
  exact .walk g ⟨preserves_registers _ 3 (by decide),preserves_registers _ 4 (by decide)⟩
    (.scalar ⟨c.code,c.executable⟩ sail_image run) (fun env {_ _ _ _ _} way => accept env (.native way))

theorem sumPrefix (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (r : Entrance.Sum.Reach ctx.place l v p a u s i t ops) : Flow ctx child s (nativeEvents ops) t := by
  induction r with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.head)
    have run := enter.append (addition accept enter.next turn.site.machine turn.add.replay)
    have store := run.append (.wrapper run.next turn.store)
    simpa only [nativeEvents,List.map_append] using store.append (.wrapper store.next turn.tail)

theorem sums (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (r : Entrance.Sum.Loop ctx.place l v p a u s ops t) : Flow ctx child s (nativeEvents ops) t := by
  cases r with
  | finish reach _ last _ =>
    have middle := sumPrefix accept g reach
    simpa only [nativeEvents,List.map_append] using middle.append (.wrapper middle.next last)

theorem multiplyAt {c : Crypto.Kzg.FrMul.RISCV64.Invocation (Entrance.Powers.target ctx.place)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (eq : c.cpu = s) (run : Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.Run c ops) :
    Flow ctx child s (nativeEvents ops) (Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.out s) := by
  subst s
  exact multiply accept g run

theorem updates {sum coeff : Array Fr} {n : Nat}
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Decoder ctx)) (g : Rights ctx s)
    (r : Integrate.Reach ctx.place l v p a poly u i sum coeff s n t ops) : Flow ctx child s (nativeEvents ops) t := by
  induction r with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.prep)
    have product := enter.append (multiplyAt mul enter.next turn.first.machine turn.product)
    have args := product.append (.wrapper product.next turn.middle)
    have total := args.append (addition add args.next turn.last.machine turn.total.replay)
    have store := total.append (.wrapper total.next turn.copy)
    simpa only [nativeEvents,List.map_append] using store.append (.wrapper store.next turn.step)


#print axioms addition
#print axioms sumPrefix
#print axioms sums
#print axioms multiplyAt
#print axioms updates
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Native
