import Proofs.KzgFk20.RISCVPadPublic
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.RISCV64.Linked (Loaded Replay fragment_replay checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (observations_append)
variable {base : Addr}

structure Available (base : Addr) (s : CPU) : Prop where
  code : Loaded (imagesAt base) s.mem
  exec : CodeGrants ((imagesAt base).bytes ()) ((imagesAt base).address ()) s

def Runs (base : Addr) (s : CPU) (ops : List Op) :=
  Replay (imagesAt base) s (observations ops s) (execute ops s)

variable {l r : List Op}

theorem Available.after (a : Available base s) (h : Runs base s l) : Available base (execute l s) :=
  ⟨Replay.keeps_code h a.code,Replay.keeps_exec (r := ()) h a.exec⟩

theorem Runs.join (x : Runs base s l) (y : Runs base (execute l s) r) :
    Runs base s (l ++ r) := by
  rw [Runs,observations_append,execute_join]
  exact Replay.append x y

theorem Available.run (a : Available base s) (check : checkFragment referenceImages () off l = true)
    (pc : s.pc = base + word off) (data : DataGrants l s) : Runs base s l :=
  fragment_replay (fragment base off l check) pc a.code a.exec data

theorem copy_second_ok : checkFragment referenceImages () 220 copyX = true :=
  copy_axes ▸ fragments.copyYOK

theorem entry_plus (pc : o.pc = base + 158#64) (h : AtWord o c s i j off) :
    s.pc = base + word (158 + off) := by
  rw [h.pc,pc,word,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem axisX_replay (h : PadEntry o c) (p : PermittedPad c)
    (pc : o.pc = base + 158#64) (a0 : Available base o) : Runs base o axisX := by
  have x0 := padX_ready h
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have r0 := a0.run fragments.padXOK pc padX_grants
  have a1 := a0.after r0
  have r1 := a1.run fragments.copyXOK (entry_plus pc x0) (x0.copy_allowed p (by decide) (by decide))
  have a2 := a1.after r1
  have r2 := a2.run fragments.copyXOK (entry_plus pc x1) (x1.copy_allowed p (by decide) (by decide))
  have a3 := a2.after r2
  have r3 := a3.run fragments.copyXOK (entry_plus pc x2) (x2.copy_allowed p (by decide) (by decide))
  have a4 := a3.after r3
  have r4 := a4.run fragments.copyXOK (entry_plus pc x3) (x3.copy_allowed p (by decide) (by decide))
  have a5 := a4.after r4
  have r5 := a5.run fragments.copyXOK (entry_plus pc x4) (x4.copy_allowed p (by decide) (by decide))
  have a6 := a5.after r5
  have r6 := a6.run fragments.copyXOK (entry_plus pc x5) (x5.copy_allowed p (by decide) (by decide))
  unfold axisX
  simp only [Runs,observations_append,execute_join]
  exact Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (show Replay (imagesAt base) _ _ _ from r0) r1) r2) r3) r4) r5) r6

theorem axisY_replay (h : PadEntry o c) (a : AtWord o c s 0 6 44) (p : PermittedPad c)
    (pc : o.pc = base + 158#64) (a0 : Available base s) : Runs base s axisY := by
  have x0 := padY_ready h a
  have x1 := x0.copy (by decide) (by decide)
  have x2 := x1.copy (by decide) (by decide)
  have x3 := x2.copy (by decide) (by decide)
  have x4 := x3.copy (by decide) (by decide)
  have x5 := x4.copy (by decide) (by decide)
  have r0 := a0.run fragments.padYOK (entry_plus pc a) padY_grants
  have a1 := a0.after r0
  have r1 := a1.run copy_second_ok (entry_plus pc x0) (x0.copy_allowed p (by decide) (by decide))
  have a2 := a1.after r1
  have r2 := a2.run copy_second_ok (entry_plus pc x1) (x1.copy_allowed p (by decide) (by decide))
  have a3 := a2.after r2
  have r3 := a3.run copy_second_ok (entry_plus pc x2) (x2.copy_allowed p (by decide) (by decide))
  have a4 := a3.after r3
  have r4 := a4.run copy_second_ok (entry_plus pc x3) (x3.copy_allowed p (by decide) (by decide))
  have a5 := a4.after r4
  have r5 := a5.run copy_second_ok (entry_plus pc x4) (x4.copy_allowed p (by decide) (by decide))
  have a6 := a5.after r5
  have r6 := a6.run copy_second_ok (entry_plus pc x5) (x5.copy_allowed p (by decide) (by decide))
  unfold axisY
  simp only [Runs,observations_append,execute_join]
  exact Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (show Replay (imagesAt base) _ _ _ from r0) r1) r2) r3) r4) r5) r6

theorem axisZ_replay (h : PadEntry o c) (a : AtWord o c s 6 6 80) (p : PermittedPad c)
    (pc : o.pc = base + 158#64) (a0 : Available base s) : Runs base s axisZ := by
  have x0 := padZ_ready h a
  have x1 := x0.zero (by decide)
  have x2 := x1.zero (by decide)
  have x3 := x2.zero (by decide)
  have x4 := x3.zero (by decide)
  have x5 := x4.zero (by decide)
  have r0 := a0.run fragments.padZOK (entry_plus pc a) padZ_grants
  have a1 := a0.after r0
  have r1 := a1.run fragments.zeroZOK (entry_plus pc x0) (x0.clear_allowed p (by decide))
  have a2 := a1.after r1
  have r2 := a2.run fragments.zeroZOK (entry_plus pc x1) (x1.clear_allowed p (by decide))
  have a3 := a2.after r2
  have r3 := a3.run fragments.zeroZOK (entry_plus pc x2) (x2.clear_allowed p (by decide))
  have a4 := a3.after r3
  have r4 := a4.run fragments.zeroZOK (entry_plus pc x3) (x3.clear_allowed p (by decide))
  have a5 := a4.after r4
  have r5 := a5.run fragments.zeroZOK (entry_plus pc x4) (x4.clear_allowed p (by decide))
  have a6 := a5.after r5
  have r6 := a6.run fragments.zeroZOK (entry_plus pc x5) (x5.clear_allowed p (by decide))
  unfold axisZ
  simp only [Runs,observations_append,execute_join]
  exact Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (Replay.append (show Replay (imagesAt base) _ _ _ from r0) r1) r2) r3) r4) r5) r6

theorem pad_replay (h : PadEntry o c) (p : PermittedPad c)
    (pc : o.pc = base + 158#64) (a : Available base o) :
    Replay (imagesAt base) o (observations pad o) (execute pad o) := by
  have x := axisX_finish h
  have y := axisY_finish h x
  have first := axisX_replay h p pc a
  have middle := axisY_replay h x p pc (a.after first)
  have last := axisZ_replay h y p pc ((a.after first).after middle)
  simp only [pad_axes,observations_append,execute_join]
  exact Replay.append (Replay.append first middle) last

#print axioms pad_replay

end Crypto.Kzg.Fk20.RISCV64
