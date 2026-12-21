import Proofs.KzgVerifyCellKzgProofBatch.X86PowerCursor

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof computeVerifyCellKzgProofBatchChallenge)
open Crypto.Reference.KzgCellIndices (indexValue)
open Crypto.Kzg.BatchImages (CellRoutine)
open X86 (Cpu)
open Crypto.Kzg.CellChallenge.X86_64 (Image)
open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

variable {c : Context} {l : Layout} {v : Input} {s u : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof} {es : Array CellChallenge.Entry} {image : Image}
  {h : Invocation c l v u p ys ps es s} {outer : Crypto.Baseline.BorrowScope} {j : Delivery image h outer} {xs log : List Crypto.X86_64.Event} {out : Cpu}

open Powers (Bank Gate branch)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress challenge)
open Crypto.X86_64 (byteView byteView_read64)

theorem Segment.bank (seg : Segment j xs log out) (held : j.Held (stack u).localFrame) :
    Bank l v (stack u) p out := by
  have b := seg.bindings held
  refine ⟨h.path.done.state.table.room,b.sp,
    seg.saved.2.2.2.2.2.2.1.trans h.path.input.work,?_,b.columns,b.kept⟩
  have eq : Rows.count out = Rows.count s := by
    rw [Rows.count,Rows.count,seg.saved.1,h.path.done.state.bind.sp,byteView_read64,byteView_read64]
    exact seg.slot held 112 (by decide)
  exact (congrArg BitVec.toNat eq).trans h.path.done.state.size

#print axioms Segment.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge.Delivery

namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open X86 (Cpu)
open Crypto.X86_64 (byteView)

structure Begin (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (s : Cpu) : Prop where
  gate : Gate c v.commitments.size s
  bank : Bank l v k p s
  data : Progress l v x 0 (byteView s.mem)

structure Permit (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  pool : Literal (byteView s.mem) (literal c.base) (l.scratch v)
  rights : Grants c .seed s

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : Cpu} {x : Fr} {p : Prefix}

theorem Begin.state (h : Begin c l v k p x s) :
    Bank l v k p (branch s) ∧ Progress l v x 0 (byteView (branch s).mem) := by
  have mem := h.gate.effect.2.1
  refine ⟨h.bank.transfer h.gate.effect.1 ?_,?_⟩
  · rw [mem]; exact fun _ _ => rfl
  · rw [mem]; exact h.data

theorem Begin.seed (h : Begin c l v k p x s) (pos : 0 < v.commitments.size)
    (a : Permit c l v (branch s)) : Seed c l v k (branch s) := by
  have pc := h.gate.effect.2.2
  rw [if_neg (Nat.ne_of_gt pos)] at pc
  exact ⟨pc,Blocks.sameImage h.gate.image h.gate.effect.2.1,h.bank.room,pos,h.state.1.dest,
    a.pool,h.gate.effect.1.2.2.2.2.2.2.2.trans h.gate.live,h.state.1.sp,a.rights⟩

theorem Begin.paired (h : Begin c l v k p x s) (g : Begin c l v k p x t)
    (pos : 0 < v.commitments.size) (a : Permit c l v (branch s)) (b : Permit c l v (branch t)) :
    ∃ log, Path c s log (seeded (branch s)) ∧ Path c t log (seeded (branch t)) ∧
      log.length = 16 ∧ Cursor c l v k p x 1 (seeded (branch s)) ∧
        Cursor c l v k p x 1 (seeded (branch t)) := by
  obtain ⟨first,ha,ga,na⟩ := h.gate.paired g.gate (h.bank.sp.trans g.bank.sp.symm)
  have left := h.seed pos a
  have right := g.seed pos b
  obtain ⟨last,hb,gb,nb⟩ := left.paired right (h.state.1.sp.trans g.state.1.sp.symm)
  exact ⟨_,ha.append hb,ga.append gb,by rw [List.length_append,na,nb],
    left.start h.state.1 h.state.2,right.start g.state.1 g.state.2⟩

theorem Begin.empty (h : Begin c l v k p x s) (g : Begin c l v k p x t)
    (zero : v.commitments.size = 0) :
    ∃ log, Path c s log (branch s) ∧ Path c t log (branch t) ∧ log.length = 4 ∧
      (branch s).rip = c.base + 924#64 ∧ (branch t).rip = c.base + 924#64 ∧
      Progress l v x v.commitments.size (byteView (branch s).mem) ∧
      Progress l v x v.commitments.size (byteView (branch t).mem) := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
