import Proofs.KzgVerifyCellKzgProofBatch.X86PacketRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.BlsPairingCheck.X86_64 (Call Allowed instructionBound)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}
variable {z y : Cpu} {log : Events}

structure Inputs (l : Layout) (v : Input) (a : Values) (z s : Cpu) : Prop where
  room : Table.Room l v (stack z)
  points : Assembly.Terms v (l.scratch v) (byteView s.mem) a
  stored : TrustedSetupOfBytes.Settings l.settings (byteView s.mem) v.setup

structure Plan (c : Context) (l : Layout) (v : Input) (z s : Cpu) : Prop where
  start : Resources c l v (stack z).body s
  call : ∀ {xs t}, Run c l v (stack z).body s xs t →
    ∃ child : Call (CellRoutine.target Finish.site c.base),
      Check c l v z t child ∧
      (∀ i q, (l.source i).Contains q → child.sc.protected q)

inductive Complete (c : Context) (l : Layout) (v : Input) (z s : Cpu) :
    Events → Cpu → Prop where
  | mk {xs ys t u} {child : Call (CellRoutine.target Finish.site c.base)}
      (packet : Run c l v (stack z).body s xs t)
      (args : Check c l v z t child)
      (covered : ∀ i q, (l.source i).Contains q → child.sc.protected q)
      (execute : Crypto.BlsPairingCheck.X86_64.Path child.cpu child.auth child.cpu ys u) (result : child.Result u)
      (allowed : Allowed child.sc ys)
      (bound : ys.length ≤ instructionBound 2) :
      Complete c l v z s (xs ++ enterLog c .check t ++ ys) u

variable {final : Cpu}

theorem Complete.bound (r : Complete c l v z s log final) :
    log.length ≤ cost c + 4 + instructionBound 2 := by
  cases r with
  | mk packet args _ _ _ _ bound =>
    rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add packet.bound (args.here.paired args.here).2) bound

theorem Complete.answer (r : Complete c l v z s log final)
    (ok : Values.Valid v cs es ps a) (data : Inputs l v a z s) :
    final.rip = c.base + 2322#64 ∧ Finish.Answer l v final := by
  cases r with
  | mk packet args _ _ result _ _ =>
    exact (args.call (packet.packet data.room data.points data.stored)).answer ok result

open Crypto.BlsPairingCheck.X86_64 (Outcome)

theorem serialResult {base : Address} (p : Call base) {e : Events}
    (path : Crypto.BlsPairingCheck.X86_64.Path p.cpu p.auth p.cpu e s)
    (value : Outcome p.cpu s p.xs) : p.Result s := by
  refine ⟨?_,value.link,value.live,value.stack,value.saved,path.platform⟩
  apply p.protection.publish p.entry.access.frame p.input.data.input value.value value.frame
  intro q held
  rfl

theorem Plan.paired (h : Plan c l v z s) (g : Plan c l v y t)
    (same : stack z = stack y) (_valid : Values.Valid v cs es ps a)
    (one : Inputs l v a z s) (two : Inputs l v a y t) :
    ∃ xs u w, Complete c l v z s xs u ∧ Complete c l v y t xs w := by
  have start : Resources c l v (stack z).body t := by rw [same];exact g.start
  obtain ⟨xs,b,d,f,k⟩ := h.start.pair start
  rw [same] at k
  obtain ⟨i,first,firstScope⟩ := h.call f
  obtain ⟨j,other,otherScope⟩ := g.call k
  have input := f.packet one.room one.points one.stored
  have input' := k.packet two.room two.points two.stored
  have p := first.call input
  have q := other.call input'
  have shared : i.Same j := ⟨⟨i.pc.trans j.pc.symm,
    by rw [first.fields.2.2.2.1,other.fields.2.2.2.1,same],
    p.link.trans q.link.symm,p.args.trans q.args.symm⟩,
    p.inputs.trans ((p.data.same q.data).trans q.inputs.symm)⟩
  have second := j.input
  rw [← shared.2] at second
  obtain ⟨u,w,ys,bound,left,right,m,n⟩ :=
    Crypto.BlsPairingCheck.X86_64.serial i.entry j.entry shared.1 i.input second
  rw [shared.2] at n
  rw [p.args] at bound
  have here : Here c .check l v (stack z).body d := by rw [same];exact other.here
  have eq := (first.here.paired here).1
  refine ⟨_,u,w,.mk f first firstScope left (serialResult i left m) (left.rights i.perm) bound,?_⟩
  rw [eq]
  exact .mk k other otherScope right (serialResult j right n) (right.rights j.perm) bound

#print axioms Complete.bound
#print axioms Complete.answer
#print axioms serialResult
#print axioms Plan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
