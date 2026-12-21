import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateReach
import Proofs.KzgVerifyCellKzgProofBatch.X86WeightedFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : Cpu} {v : Input} {l : Layout}
    {e f d : Log} {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}

open Entrance
open EthLib.Cryptography.Bls (Fr)
variable {a : Values} {poly : Array CosetEvals} {protect : Address → Prop} {i : Nat}

theorem multiplyAt {c : Crypto.Kzg.FrMul.X86_64.Invocation (Entrance.Powers.target ctx.place)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s)
    (auth : c.authority = ctx.place.auth) (eq : c.cpu = s) (run : Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.Run c e) :
    Flow ctx child s e (Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.out s) := by
  subst s
  exact multiply accept g auth run

theorem updates {sum coeff : Array Fr} {n : Nat}
    (mul : Contains child (Multiplying ctx)) (add : Contains child (Adding ctx))
    (vec : Contains child (VectorSchedule ctx)) (g : Rights ctx s)
    (r : Integrate.Reach ctx.place l v p a poly u i sum coeff s n t e) : Flow ctx child s e t := by
  induction r with
  | start => exact .nil g
  | step _ turn ih =>
    have enter := ih.append (.wrapper ih.next turn.prep)
    have product := enter.append (multiplyAt mul enter.next turn.first.authority turn.first.machine turn.product)
    have args := product.append (.wrapper product.next turn.middle)
    have total := args.append (addition add args.next turn.last.child turn.last.authority turn.total.replay)
    obtain ⟨_,_,eq,prep,walk⟩ := turn.copy
    rw [eq,← List.append_assoc]
    have head := total.append (.wrapper total.next prep)
    have store := head.append (vectors vec head.next walk)
    exact store.append (.wrapper store.next turn.step)

#print axioms multiplyAt
#print axioms updates
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
