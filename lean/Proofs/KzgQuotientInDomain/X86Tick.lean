import Proofs.KzgQuotientInDomain.X86TickTrace

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {b : Bool} {es : List (Event)}

structure Ticked (c : Context) (s t : Cpu) (i : Nat) (b : Bool) (es : List (Event)) : Prop where
  path : c.Path s es t
  stable : Outside c.frame.area (view s) (view t)
  after : AtIndex c t (i+1) (destination b i)


theorem tick_native (h : AtIndex c s i (tickAt b)) :
    let n := index s + 1#64
    let t := tick b s
    t.regs = s.regs.set .rcx n ∧ t.mem = s.mem.writeSize .q (counter s) n ∧
      t.rip = s.rip + (if n < 4096#64 then (if b then -133#64 else -50#64)
        else (if b then 27#64 else 23#64)) ∧ t.ms = none := by
  have z := h.running.active.ready.rights
  have live := h.running.live
  cases b
  · apply next_effect s live
    rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact (z.code 53 (by cases c.adx <;> decide +kernel)).1
  · apply advance_effect s live
    rw [h.pc,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact (z.code 174 (by cases c.adx <;> decide +kernel)).1

theorem tick_checked (h : AtIndex c s i (tickAt b)) (hi : i < 4096) :
    Ticked c s (tick b s) i b (tickEvents b s) := by
  have run := h.running
  have l := run.active.ready.layout
  have g := space l
  obtain ⟨regs,mem,pc,live⟩ := tick_native h
  have path := tick_path h live
  have eq : view (tick b s) = (view s).write64 (counter s) (index s + 1#64) := by
    rw [view,mem,Crypto.X86_64.byteView_write64]
  have only : Outside (cell c.entry) (view s) (view (tick b s)) := by
    rw [eq,run.regs.counter_eq]
    exact tick_outside l _ _
  have unchanged := Preserved.stack (r := c.req) only g.inside g.saved
  have active := run.active.step path unchanged
  have saved : Registers c.entry (tick b s) := by
    have r := run.regs
    constructor <;> rw [regs,Regs.get_set_ne _ _ _ _ (by decide)]
    all_goals first | exact r.stack | exact r.dest | exact r.point | exact r.poly | exact r.value |
      exact r.roots | exact r.factors
  refine ⟨path,fun p hp => only p (mt (g.inside p) hp),
    ⟨⟨active,saved,live,run.mulCode,run.target,run.resume⟩,?_,?_⟩⟩
  · rw [pc,h.pc,h.indexEq,destination,if_congr (tick_test hi) rfl rfl,BitVec.add_assoc]
    split <;> cases b <;> rfl
  · rw [tick_index run.regs saved _ eq,h.indexEq,BitVec.ofNat_add]

theorem tick_pair (h : AtIndex c s i (tickAt b)) (g : AtIndex d t i (tickAt b)) (same : Public c d)
    (hi : i < 4096) :
    ∃ u v es, Ticked c s u i b es ∧ Ticked d t v i b es ∧ es.length ≤ 5 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp :=
    h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
  obtain ⟨e,n⟩ := tick_public b pc sp h.running.live g.running.live
  exact ⟨_,_,_,tick_checked h hi,by rw [e];exact tick_checked g hi,n⟩

end Crypto.Kzg.QuotientInDomain.X86_64
