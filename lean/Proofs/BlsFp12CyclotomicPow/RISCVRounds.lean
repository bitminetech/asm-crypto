import Proofs.BlsFp12CyclotomicPow.RISCVRoundCall
import Proofs.BlsFp12CyclotomicPow.RISCVBoundaryPublic
import Proofs.BlsFp12CyclotomicPow.RISCVRoundControl

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

structure LoopHead (start now : CPU) (i : Nat) : Prop where
  state : Running start now
  pc : now.pc = start.pc + 0x8c#64
  index : now.reg 20#5 = BitVec.ofNat 64 i
  value : values now.mem (resultRegion start).base =
    fromFp12 (baseValue start ^ highBits (exponent start) (i + 1))

structure LoopDone (start now : CPU) : Prop where
  state : Running start now
  pc : now.pc = start.pc + 0xcc#64
  value : values now.mem (resultRegion start).base =
    fromFp12 (baseValue start ^ (exponent start).toNat)

theorem test_public {s t : CPU} (pc : s.pc = t.pc) :
    observations bitCode s = observations bitCode t := by
  change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 4#64 + 4#64) 4]] = _
  rw [pc]
  rfl

theorem latch_public (top : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (loopLatch top) s = observations (loopLatch top) t := by
  cases top <;>
    change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 4]] = _ <;> rw [pc] <;> rfl

def accum (start : CPU) (i : Nat) := baseValue start ^ highBits (exponent start) i

structure Tested (start s : CPU) (i : Fin 64) : Prop where
  state : Running start s
  pc : s.pc = start.pc + (if (exponent start).getLsbD i.val then 0xa0#64 else 0xac#64)
  counter : s.reg 20#5 = BitVec.ofNat 64 i.val
  value : values (s.mem) (scratch start).base = fromFp12 (accum start (i.val + 1)).cyclotomicSquare

structure Next (start s : CPU) (i : Fin 64) : Prop where
  state : Running start s
  pc : s.pc = start.pc + 0xc6#64
  counter : s.reg 20#5 = BitVec.ofNat 64 i.val
  value : values (s.mem) (resultRegion start).base = fromFp12 (accum start i.val)


theorem tested_run {base : Addr} (c : Invocation base) {s u : CPU} {i : Fin 64}
    (sq : CallResult c.cpu s u .square (accum c.cpu (i.val + 1)).cyclotomicSquare)
    (index : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    Path c.cpu u (observations bitCode u) (execute bitCode u) ∧ Tested c.cpu (execute bitCode u) i := by
  obtain ⟨path,ready,mem,count,pc⟩ := bit_run c u sq.state sq.pc i (sq.idx.trans index)
  refine ⟨path,ready,pc,count.trans (sq.idx.trans index),?_⟩
  rw [mem]
  exact sq.value

def backTrace (s : CPU) :=
  observations copyBackArgs s ++ loopObservations copyCycle 72 (execute copyBackArgs s)

theorem tested_copy {base : Addr} (c : Invocation base) {s : CPU} {i : Fin 64}
    (h : Tested c.cpu s i) (bit : (exponent c.cpu).getLsbD i.val = false) :
    ∃ out, Path c.cpu s (backTrace s) out ∧ Next c.cpu out i := by
  have pc := h.pc
  rw [bit] at pc
  obtain ⟨out,run,done⟩ := copy_back c s h.state pc
  have correct := round_correct (baseValue c.cpu) c.subgroup (exponent c.cpu) i.val
  rw [bit] at correct
  exact ⟨out,run,done.state,done.pc,done.count.trans h.counter,done.value.trans (h.value.trans (congrArg fromFp12 correct))⟩

theorem Tested.mul {start s : CPU} {i : Fin 64} (h : Tested start s i)
    (bit : (exponent start).getLsbD i.val = true) :
    BeforeCall start s .multiply i (accum start (i.val + 1)).cyclotomicSquare := by
  have pc := h.pc
  rw [bit] at pc
  exact ⟨h.state,pc,h.counter,h.value⟩

theorem after_mul {base : Addr} (c : Invocation base) {s t : CPU} {i : Fin 64}
    (h : CallResult c.cpu s t .multiply ((accum c.cpu (i.val + 1)).cyclotomicSquare * baseValue c.cpu))
    (index : s.reg 20#5 = BitVec.ofNat 64 i.val)
    (bit : (exponent c.cpu).getLsbD i.val = true) :
    ∃ out, Path c.cpu t (jumpTrace c.cpu.pc false) out ∧ Next c.cpu out i := by
  have run := jump_run c t false h.state.context h.pc
  have correct := round_correct (baseValue c.cpu) c.subgroup (exponent c.cpu) i.val
  rw [bit] at correct
  have p := h.state.pointers
  exact ⟨_,run,⟨h.state.context.of_mem_eq rfl,p.dst,p.src,p.exponent,p.sp⟩,
    rfl,h.idx.trans index,h.value.trans (congrArg fromFp12 correct)⟩

def Finished (start s : CPU) (i : Fin 64) :=
  (i.val = 0 → LoopDone start s) ∧ (∀ j, i.val = j + 1 → LoopHead start s j)

theorem finish_round {base : Addr} (c : Invocation base) {next : CPU} {i : Fin 64} (h : Next c.cpu next i) :
    ∃ out, Path c.cpu next (observations (loopLatch false) next) out ∧ Finished c.cpu out i := by
  obtain ⟨latchPath, latchState, latchMem, latchIndex, latchPC⟩ :=
    latch_run c next h.state false h.pc i h.counter
  let out := execute (loopLatch false) next
  have val : values out.mem (resultRegion c.cpu).base = fromFp12 (accum c.cpu i.val) := by
    rw [latchMem]
    exact h.value
  refine ⟨out,latchPath,?_,?_⟩
  · intro zero
    refine ⟨latchState, by simpa [latchTarget, zero] using latchPC, ?_⟩
    rw [val, accum, zero, prefix_zero]
  · intro j hj
    have positive : i.val ≠ 0 := by omega
    refine ⟨latchState, by simpa [latchTarget, positive] using latchPC, ?_, by simpa only [hj] using val⟩
    rw [latchIndex, hj, BitVec.ofNat_add]
    bv_omega
end Crypto.BlsFp12CyclotomicPow.RISCV64
