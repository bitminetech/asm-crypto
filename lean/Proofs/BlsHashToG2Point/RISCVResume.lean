import Proofs.BlsHashToG2Point.RISCVStages

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

structure Resumed (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  work : t.reg 19 = s.reg 19
  point : t.reg 20 = s.reg 20
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4

variable {l : Layout} {base : BitVec 64} {sc : BorrowScope} {s t : CPU} {e : List (List Access)}

theorem Route.resumed (path : Route l base sc s e t) : Resumed s t := by
  cases path with
  | convert _ r =>
    have a := r.result
    exact ⟨a.pc,a.stack,a.saved 4,a.saved 5,a.platform.1,a.platform.2⟩
  | map _ r =>
    have a := r.abi
    exact ⟨a.returned,a.stack,a.saved 4,a.saved 5,a.fixed _ (by decide),a.fixed _ (by decide)⟩
  | iso _ r =>
    have a := r.serial
    exact ⟨a.returns,a.stack,a.regs 19 (by decide),a.regs 20 (by decide),
      a.regs 3 (by decide),a.regs 4 (by decide)⟩
  | add h r =>
    have a := r.caller
    have run : BlsG2Add.RISCV64.Path s s e t := r.path.rebase (by intro id; cases id <;> rfl)
    exact ⟨a.pc,a.sp,a.saved 4,a.saved 5,run.platform h.placed _ (.inl rfl),
      run.platform h.placed _ (.inr rfl)⟩

theorem Route.frame (room : Room l (s.reg 2) 2976) (path : Route l base sc s e t) (p : BitVec 64)
    (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.reg 2) 2976).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have away (v : l.Valid) (b : Block) : ¬(l.area b).Contains p :=
    fun hit => work (v.inside b p hit)
  cases path with
  | convert h r =>
    have stk (hit : (stackRegion (s.reg 2) 336).Contains p) : False :=
      stack ((show Room l (s.reg 2) 2976 from room).sub (by decide : 336 ≤ 2976) hit)
    apply r.frame
    change ¬ ((BlsFpFromBytes64.RISCV64.output s).Contains p ∨ (BlsFpFromBytes64.RISCV64.stack s).Contains p)
    rw [h.dst]
    exact fun a => a.elim (away h.room.valid _) stk
  | map h r =>
    have stk (hit : (stackRegion (s.reg 2) 2544).Contains p) : False :=
      stack ((show Room l (s.reg 2) 2976 from room).sub (by decide : 2544 ≤ 2976) hit)
    apply r.frame
    change ¬ ((BlsSimpleSwu.RISCV64.output s).Contains p ∨ (BlsSimpleSwu.RISCV64.frame s).Contains p)
    rw [h.dst]
    exact fun a => a.elim (away h.room.valid _) stk
  | iso h r =>
    have stk (hit : (stackRegion (s.reg 2) 1840).Contains p) : False :=
      stack ((show Room l (s.reg 2) 2976 from room).sub (by decide : 1840 ≤ 2976) hit)
    exact r.serial.frame p stk (by change ¬(BlsIsoMapG2.RISCV64.outputArea s).Contains p; rw [h.output_eq]; exact away h.room.valid _)
  | add h r =>
    have stk (hit : (stackRegion (s.reg 2) 2064).Contains p) : False :=
      stack ((show Room l (s.reg 2) 2976 from room).sub (by decide : 2064 ≤ 2976) hit)
    apply r.frame
    change ¬ ((BlsG2Double.pointRegion (BlsG2Add.RISCV64.layout s).destination).Contains p ∨
      (BlsG2Add.RISCV64.stackRegion s).Contains p)
    rw [h.output]
    exact fun a => a.elim (away h.room.valid .sum) stk

#print axioms Route.resumed
#print axioms Route.frame

end Crypto.BlsHashToG2Point.RISCV64.Stages
