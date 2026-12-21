import Proofs.KzgVerifyCellKzgProofBatch.RISCVScaleInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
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

attribute [local irreducible] Scaling.init

structure Start (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (es : Array CosetEvals)
    (u s : CPU) : Prop where
  pc : s.pc = c.base + 1028#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  source : Accumulator.Source l v y es v.commitments.size s.mem
  rights : Grants c .init s

variable (h : Start c l v p y es u s)
include h

theorem Start.path :
    Path c s (observations (code .init) s) (init s) :=
  replay (c := c) .init s h.pc h.image h.rights

theorem Start.pair (g : Start c l v p y es w t) (_same : stack u = stack w) :
    ∃ log, Path c s log (init s) ∧ Path c t log (init t) ∧ log.length = 9 := by
  have pc := h.pc.trans g.pc.symm
  have work := h.bank.work.trans g.bank.work.symm
  have eq := init_trace s t pc work
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Start.memory :
    (init s).mem = Scaling.init s.mem (Scaling.exponent l v).base := by
  rw [(init_effect s).2.2.2.2,h.bank.work,Scaling.address];rfl

theorem Start.outside (q : Address) (_free : ¬(stack u).full.Contains q)
    (away : ¬(Scaling.exponent l v).Contains q) :
    (init s).mem.cells q = s.mem.cells q := by
  rw [h.memory]
  exact (Scaling.init_stored h.bank.room _).frame q away

theorem Start.cursor : Cursor c l v p y es u 0 (init s) := by
  have room := h.bank.room
  have keep := (init_effect s).1
  have localSame : Unchanged s.mem (Scaling.init s.mem (Scaling.exponent l v).base)
      (stack u).localFrame := fun q hit =>
    (Scaling.init_stored room _).frame q (fun bad => room.space.scratch q
      ⟨Stack.local_in room.space.room q hit,(Scaling.exponent_info room).1.inside q bad⟩)
  refine ⟨?_,Blocks.keep h.path h.image,h.bank.move keep ?_,Scaling.start room h.source ?_ ?_,?_, ?_⟩
  · rw [(init_effect s).2.1,h.pc,BitVec.add_assoc];rfl
  · intro off small
    rw [h.memory]
    exact room.localWord localSame off (by omega)
  · rw [h.memory]
    exact (Scaling.init_stored room _).result
  · exact fun q hit => h.outside q (fun bad => room.space.scratch q ⟨bad,hit⟩)
  · rw [(init_effect s).2.2.2.1,h.bank.work,Scaling.temp_base];rfl
  · rw [(init_effect s).2.2.1];rfl

#print axioms Start.path
#print axioms Start.pair
#print axioms Start.memory
#print axioms Start.outside
#print axioms Start.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Scale
