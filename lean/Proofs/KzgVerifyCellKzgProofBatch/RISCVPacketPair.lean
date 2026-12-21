import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Finish (Call)
open Crypto.BlsPairingCheck.RISCV64 (Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
variable {z y : CPU} {log : BlsPairingCheck.RISCV64.Trace}

structure Inputs (l : Layout) (v : Input) (a : Values) (z s : CPU) : Prop where
  room : Table.Room l v (stack z)
  points : Assembly.Terms v (l.scratch v) s.mem a
  stored : TrustedSetupOfBytes.Settings l.settings s.mem v.setup

open Crypto.Baseline (BorrowScope)
variable {outer other : BorrowScope}

structure Plan (outer : BorrowScope) (c : Context) (l : Layout) (v : Input) (z s : CPU) : Prop where
  start : Resources c l v (stack z).body s
  call : ∀ {xs t}, Run c l v (stack z).body s xs t →
    ∃ child : Call (CellRoutine.target Finish.site c.base),
      Check c l v z t child ∧
      (∀ i q, (l.source i).Contains q → child.sc.protected q) ∧ child.sc = outer

open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
inductive Complete (outer : BorrowScope) (c : Context) (l : Layout) (v : Input) (z s : CPU) :
    BlsPairingCheck.RISCV64.Trace → CPU → Prop where
  | mk {xs ys t u} {child : Call (CellRoutine.target Finish.site c.base)}
      (packet : Run c l v (stack z).body s xs t)
      (args : Check c l v z t child)
      (covered : ∀ i q, (l.source i).Contains q → child.sc.protected q) (scope : child.sc = outer)
      (execute : child.Run ys u) (result : child.Result u)
      (allowed : Allowed child.sc ys)
      (bound : ys.length ≤ instructionBound 2) :
      Complete outer c l v z s (nativeEvents (xs ++ enterLog c .check t) ++ ys) u

variable {final : CPU}

theorem Complete.bound (r : Complete outer c l v z s log final) :
    log.length ≤ cost c + 7 + instructionBound 2 := by
  cases r with
  | mk packet args _ _ _ _ _ bound =>
    rw [List.length_append,nativeEvents,List.length_map,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add packet.bound (args.here.paired args.here).2) bound

theorem Complete.answer (r : Complete outer c l v z s log final)
    (ok : Values.Valid v cs es ps a) (data : Inputs l v a z s) :
    final.pc = c.base + 1332#64 ∧ Finish.Answer l v final := by
  cases r with
  | mk packet args _ _ _ result _ _ =>
    exact (args.call (packet.packet data.room data.points data.stored)).answer ok result

theorem Plan.paired (h : Plan outer c l v z s) (g : Plan other c l v y t)
    (same : stack z = stack y) (valid : Values.Valid v cs es ps a)
    (one : Inputs l v a z s) (two : Inputs l v a y t) :
    ∃ xs u w, Complete outer c l v z s xs u ∧ Complete other c l v y t xs w := by
  have start : Resources c l v (stack z).body t := by rw [same];exact g.start
  obtain ⟨xs,b,d,f,k⟩ := h.start.pair start
  rw [same] at k
  obtain ⟨i,first,firstScope,left⟩ := h.call f
  obtain ⟨j,other,otherScope,right⟩ := g.call k
  have input := f.packet one.room one.points one.stored
  have input' := k.packet two.room two.points two.stored
  obtain ⟨u,w,ys,bound,r,q,m,n,e,a,_⟩ := first.paired other same valid input input'
  have here : Here c .check l v (stack z).body d := by rw [same];exact other.here
  have eq := (first.here.paired here).1
  refine ⟨_,u,w,.mk f first firstScope left r m e bound,?_⟩
  rw [eq]
  exact .mk k other otherScope right q n a bound

#print axioms Complete.bound
#print axioms Complete.answer
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
