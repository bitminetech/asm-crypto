import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)

attribute [local irreducible] Scaling.init

structure Start (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values) (es : Array CosetEvals)
    (u s : Cpu) : Prop where
  pc : s.rip = c.base + 1618#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  source : Accumulator.Source l v y es v.commitments.size (byteView s.mem)
  live : s.ms = none
  rights : Grants c .init s

variable (h : Start c l v p y es u s)
include h

theorem Start.path :
    Path c s (Native.eventsFor (code .init) s) (init s) :=
  replay (c := c) .init s h.pc h.image h.rights

theorem Start.pair (g : Start c l v p y es w t) (same : stack u = stack w) :
    ∃ log, Path c s log (init s) ∧ Path c t log (init t) ∧ log.length = 5 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Stack.body same).trans g.bank.sp.symm)
  have work := h.bank.work.trans g.bank.work.symm
  have eq := init_trace s t h.live g.live pc sp work
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Start.memory :
    (byteView (init s).mem) = (Scaling.init (byteView s.mem) (Scaling.exponent l v).base).write64 ((stack u).body + 104#64) 0 := by
  rw [(init_effect s h.live).2.2.2,h.bank.work,Scaling.address,h.bank.sp];rfl

theorem Start.outside (q : Address) (free : ¬(stack u).full.Contains q)
    (away : ¬(Scaling.exponent l v).Contains q) :
    (byteView (init s).mem).cells q = (byteView s.mem).cells q := by
  rw [h.memory]
  refine (h.bank.room.localWrite _ 104#64 _ (by decide) q free).trans ?_
  exact (Scaling.init_stored h.bank.room _).frame q away

theorem Start.cursor : Cursor c l v p y es u 0 (init s) := by
  have room := h.bank.room
  have keep := (init_effect s h.live).1
  have localSame : Unchanged (byteView s.mem) (Scaling.init (byteView s.mem) (Scaling.exponent l v).base)
      (stack u).localFrame := fun q hit =>
    (Scaling.init_stored room _).frame q (fun bad => room.space.scratch q
      ⟨Stack.local_in room.space.room q hit,(Scaling.exponent_info room).1.inside q bad⟩)
  refine ⟨?_,h.path.keeps_code c.text h.image,h.bank.move keep ?_,Scaling.start room h.source ?_ ?_,?_,keep.2.2.2.2.2.2.2.trans h.live⟩
  · rw [(init_effect s h.live).2.1,h.pc,BitVec.add_assoc];rfl
  · intro off small
    rw [h.memory]
    refine Eq.trans (Accumulator.write_keeps room _ _ (a := 104) (b := off) (by change _ ≤ 248;decide)
      (by change _ ≤ 248;omega) (by omega)) ?_
    exact room.localWord localSame off (by omega)
  · rw [h.memory]
    have exp := (Scaling.exponent_info room).1
    refine (BatchInverse.scalar_same exp.valid rfl (fun q hit => room.localWrite _ 104#64 _ (by decide) q
      (fun bad => room.space.scratch q ⟨bad,exp.inside q hit⟩))).trans ?_
    exact (Scaling.init_stored room _).result
  · exact fun q hit => h.outside q (fun bad => room.space.scratch q ⟨bad,hit⟩)
  · rw [(init_effect s h.live).2.2.1];rfl

#print axioms Start.path
#print axioms Start.pair
#print axioms Start.memory
#print axioms Start.outside
#print axioms Start.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
