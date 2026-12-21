import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerCursor

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open Arm64 (State)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {c : Context} {l : Layout} {v : Input} {s u : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.ARM64.Imported.InstructionObservation} {out : State}

open Powers (Bank Gate branch)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress challenge)

theorem Segment.bank (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Bank l v (stack u) p out := by
  have b := seg.bindings held
  refine ⟨h.path.done.state.table.room,b.sp,
    seg.saved.2.2.2.2.2.2.1.trans h.path.input.work,?_,b.columns,b.kept⟩
  exact (congrArg BitVec.toNat seg.saved.2.2.2.2.2.2.2.2.1).trans h.path.done.state.size

#print axioms Segment.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge.Delivery

namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

structure Begin (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (s : State) : Prop where
  gate : Gate c v.commitments.size s
  bank : Bank l v k p s
  data : Progress l v x 0 s.mem

structure Permit (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  pool : Literal s.mem (literal c.base) (l.scratch v)
  align : s.spAligned = true
  grant : s.mem.canRead (s.sp + 40#64) 8 = true
  reads : ReadBlock s.mem (literal c.base)
  writes : WriteBlock s.mem (cell l v 0).base

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : State} {x : Fr} {p : Prefix}

theorem Begin.state (h : Begin c l v k p x s) :
    Bank l v k p (branch s) ∧ Progress l v x 0 (branch s).mem := by
  have mem := h.gate.effect.2.1
  refine ⟨h.bank.transfer h.gate.effect.1 ?_,?_⟩
  · rw [mem]; exact fun _ _ => rfl
  · rw [mem]; exact h.data

theorem Begin.seed (h : Begin c l v k p x s) (pos : 0 < v.commitments.size)
    (a : Permit c l v (branch s)) : Seed c l v k (branch s) := by
  have pc := h.gate.effect.2.2
  rw [if_neg (Nat.ne_of_gt pos)] at pc
  exact ⟨pc,Blocks.sameImage h.gate.image h.gate.effect.2.1,h.bank.room,pos,h.state.1.dest,
    a.pool,h.gate.effect.1.2.2.2.2.2.2.2.2.2.trans h.gate.live,a.align,a.grant,a.reads,a.writes⟩

theorem Begin.paired (h : Begin c l v k p x s) (g : Begin c l v k p x t)
    (pos : 0 < v.commitments.size) (a : Permit c l v (branch s)) (b : Permit c l v (branch t)) :
    ∃ log, Path c s log (seeded (branch s)) ∧ Path c t log (seeded (branch t)) ∧
      log.length = 11 ∧ Cursor c l v k p x 1 (seeded (branch s)) ∧
        Cursor c l v k p x 1 (seeded (branch t)) := by
  obtain ⟨first,ha,ga,na⟩ := h.gate.paired g.gate (h.bank.sp.trans g.bank.sp.symm)
  have left := h.seed pos a
  have right := g.seed pos b
  obtain ⟨last,hb,gb,nb⟩ := left.paired right (h.state.1.sp.trans g.state.1.sp.symm)
  exact ⟨_,ha.append hb,ga.append gb,by rw [List.length_append,na,nb],
    left.start h.state.1 h.state.2,right.start g.state.1 g.state.2⟩

theorem Begin.empty (h : Begin c l v k p x s) (g : Begin c l v k p x t)
    (zero : v.commitments.size = 0) :
    ∃ log, Path c s log (branch s) ∧ Path c t log (branch t) ∧ log.length = 2 ∧
      (branch s).pc = c.base + 768#64 ∧ (branch t).pc = c.base + 768#64 ∧
      Progress l v x v.commitments.size (branch s).mem ∧
      Progress l v x v.commitments.size (branch t).mem := by
  obtain ⟨first,ha,ga,na⟩ := h.gate.paired g.gate (h.bank.sp.trans g.bank.sp.symm)
  refine ⟨first,ha,ga,na,?_,?_,?_,?_⟩
  · rw [h.gate.effect.2.2,if_pos zero]
  · rw [g.gate.effect.2.2,if_pos zero]
  · rw [zero]; exact h.state.2
  · rw [zero]; exact g.state.2

#print axioms Begin.state
#print axioms Begin.seed
#print axioms Begin.paired
#print axioms Begin.empty
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
