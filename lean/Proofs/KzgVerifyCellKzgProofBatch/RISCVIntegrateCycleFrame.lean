import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateCycle

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Poly1305.RISCV64 (execute)

attribute [local irreducible] advance placed added multiplied init back entered

variable {protect : Address → Prop} {log : Events} (r : RowRun protect c l v p y es u i s log t)
include r

theorem RowRun.outside (q : Address) (held : protect q) (free : ¬(stack u).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : t.mem.cells q = s.mem.cells q := by
  obtain ⟨h,_,_,_,_,_,_,extra,interp,inner⟩ := r.ran
  have room := h.cursor.bank.room
  refine (inner.outside q free (fun bad => away ((Accumulator.usable room).inside q bad))
    (fun bad => away ((Accumulator.temporary_info room).1.inside q bad))).trans ?_
  refine (h.kept interp.child q (extra q held) (fun _ small bad =>
    free (Stack.child_in room.space.room small q bad))
    (fun bad => away ((Accumulator.buffer_ok room).inside q bad))
    (fun bad => away ((Columns.usable room.space.valid room.ready 4 (by decide)).inside q
      (Accumulator.row_inside room h.lt q bad)))).trans (h.inputFrame q free)

theorem RowRun.point (k : Linear) :
    Unchanged s.mem t.mem (Linear.output k l v) := by
  obtain ⟨h,_,_,_,_,_,_,_,interp,inner⟩ := r.ran
  have room := h.cursor.bank.room
  intro q hit
  have free : ¬(stack u).full.Contains q := fun bad =>
    room.space.scratch q ⟨bad,(Linear.output_info k room).inside q hit⟩
  refine (inner.outside q free (fun bad => Accumulator.point room k q ⟨bad,hit⟩)
    (fun bad => Accumulator.temporary_point room k q ⟨bad,hit⟩)).trans ?_
  refine ((h.frame interp.child interp.held).point room k q hit).trans (h.inputFrame q free)

theorem RowRun.column (k : Nat) (lt : k < 4) :
    Unchanged s.mem t.mem (Columns.area l v k) := by
  obtain ⟨h,_,_,_,_,_,_,_,interp,inner⟩ := r.ran
  have room := h.cursor.bank.room
  intro q hit
  have free : ¬(stack u).full.Contains q := fun bad =>
    room.space.scratch q ⟨bad,(Columns.usable room.space.valid room.ready k (by omega)).inside q hit⟩
  refine (inner.outside q free (fun bad => Accumulator.column room (i := k) (by omega) q ⟨bad,hit⟩)
    (fun bad => Accumulator.temporary_column room k (by omega) q ⟨bad,hit⟩)).trans ?_
  refine ((h.frame interp.child interp.held).column room (by omega) q hit ?_).trans (h.inputFrame q free)
  exact fun bad => Columns.separate room.space.valid room.ready lt (by decide) q
    ⟨hit,Accumulator.row_inside room h.lt q bad⟩

#print axioms RowRun.outside
#print axioms RowRun.point
#print axioms RowRun.column
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
