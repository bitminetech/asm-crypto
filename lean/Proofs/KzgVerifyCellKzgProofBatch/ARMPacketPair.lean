import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.ARM64 (Call Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
variable {z y : State} {log : Events}

structure Inputs (l : Layout) (v : Input) (a : Values) (z s : State) : Prop where
  room : Table.Room l v (stack z)
  points : Assembly.Terms v (l.scratch v) s.mem a
  stored : TrustedSetupOfBytes.Settings l.settings s.mem v.setup

structure Plan (c : Context) (l : Layout) (v : Input) (z s : State) : Prop where
  start : Resources c l v (stack z).body s
  call : ∀ {xs t}, Run c l v (stack z).body s xs t →
    ∃ child : Call (CellRoutine.target Finish.site c.base),
      Check c l v z t child ∧
      (∀ i q, (l.source i).Contains q → child.sc.protected q)

inductive Complete (c : Context) (l : Layout) (v : Input) (z s : State) :
    Events → Crypto.ARM64.CallFrame.State → Prop where
  | mk {xs ys t u} {child : Call (CellRoutine.target Finish.site c.base)}
      (packet : Run c l v (stack z).body s xs t)
      (args : Check c l v z t child)
      (covered : ∀ i q, (l.source i).Contains q → child.sc.protected q)
      (execute : child.Run (stationary child.sc) ys u) (result : child.Result u)
      (allowed : Allowed child.sc ys)
      (bound : ys.length ≤ instructionBound 2) :
      Complete c l v z s (xs ++ enterLog c .check t ++ ys) u

variable {final : Crypto.ARM64.CallFrame.State}

theorem Complete.bound (r : Complete c l v z s log final) :
    log.length ≤ cost c + 5 + instructionBound 2 := by
  cases r with
  | mk packet args _ _ _ _ bound =>
    rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add packet.bound (args.here.paired args.here).2) bound

theorem Complete.answer (r : Complete c l v z s log final)
    (ok : Values.Valid v cs es ps a) (data : Inputs l v a z s) :
    final.cpu.pc = c.base + 1836#64 ∧ Finish.Answer l v final.cpu := by
  cases r with
  | mk packet args _ _ result _ _ =>
    exact (args.call (packet.packet data.room data.points data.stored)).answer ok result

theorem Plan.paired (h : Plan c l v z s) (g : Plan c l v y t)
    (same : stack z = stack y) (valid : Values.Valid v cs es ps a)
    (one : Inputs l v a z s) (two : Inputs l v a y t) :
    ∃ xs u w, Complete c l v z s xs u ∧ Complete c l v y t xs w := by
  have start : Resources c l v (stack z).body t := by rw [same];exact g.start
  obtain ⟨xs,b,d,f,k⟩ := h.start.pair start
  rw [same] at k
  obtain ⟨i,first,firstScope⟩ := h.call f
  obtain ⟨j,other,otherScope⟩ := g.call k
  have input := f.packet one.room one.points one.stored
  have input' := k.packet two.room two.points two.stored
  obtain ⟨u,w,ys,bound,r,q,m,n,e,a,_⟩ := first.paired other same valid input input' (stationary _) (stationary _)
  have here : Here c .check l v (stack z).body d := by rw [same];exact other.here
  have eq := (first.here.paired here).1
  refine ⟨_,u,w,.mk f first firstScope r m e bound,?_⟩
  rw [eq]
  exact .mk k other otherScope q n a bound

#print axioms Complete.bound
#print axioms Complete.answer
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
