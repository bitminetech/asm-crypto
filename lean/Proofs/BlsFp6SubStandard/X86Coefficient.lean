import Proofs.BlsFp6SubStandard.X86Invocation

namespace Crypto.BlsFp6SubStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2SubStandard.X86_64 (entered resultWords coefficientValues words_same)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem widen {sha : Bool} {base : Val} {a b : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (family sha base) a s events t) (rights : Subset a b) :
    LinkedReplay (family sha base) b s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

structure Positioned {sha : Bool} {base : Val} (c : Call sha base) (i : Fin 3) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (callOffset i)
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64
  live : s.ms = none
  left : s.regs.get .rdi = (lane (left c.cpu) i).base
  right : s.regs.get .rsi = (lane (right c.cpu) i).base
  out : s.regs.get .rdx = (lane (dst c.cpu) i).base

theorem entered_position {sha : Bool} {base : Val} (c : Call sha base) :
    Positioned c 0 (entered c.cpu) := by
  refine ⟨by rw [Crypto.BlsFp2SubStandard.X86_64.entry_pc, c.pc]; rfl,
    Crypto.BlsFp2SubStandard.X86_64.enter_stack _, (entry_live _).trans c.live, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [entered, Crypto.BlsFp2SubStandard.X86_64.spills,
      Crypto.HMACSHA256.X86_64.saveRegister, Crypto.BlsFp2Add.X86_64.remembered,
      lane, offset, Crypto.HMACSHA256.regionSlice, left, right, dst, Regs.get_set_ne]

theorem invoke_ready {sha : Bool} {base : Val} {c : Call sha base} {i s}
    (p : Positioned c i s) :
    Ready c i (invoked sha base i s) := by
  refine ⟨rfl, p.live, ?_, branch_link _ _ _ _, ?_, ?_, ?_⟩
  · simp [invoked, Regs.get_set_same, p.sp, BitVec.sub_sub]
  · have get := (branch_preserves_reg sha base i s .rdi (by decide)).trans p.left
    simp [Crypto.BlsFp2SubStandard.X86_64.left, get, lane, Crypto.HMACSHA256.regionSlice]
  · have get := (branch_preserves_reg sha base i s .rsi (by decide)).trans p.right
    simp [Crypto.BlsFp2SubStandard.X86_64.right, get, lane, Crypto.HMACSHA256.regionSlice]
  · have get := (branch_preserves_reg sha base i s .rdx (by decide)).trans p.out
    simp [Crypto.BlsFp2SubStandard.X86_64.dst, get, lane, Crypto.HMACSHA256.regionSlice]

theorem invoke_path {sha : Bool} {base : Val} {c : Call sha base} {i s events}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu events s) (p : Positioned c i s) :
    LinkedReplay (family sha base) (clipped c) s [callEvent sha (callOffset i) s] (invoked sha base i s) := by
  have site : callOffset i = 13 ∨ callOffset i = 31 ∨ callOffset i = 58 := by fin_cases i <;> decide
  have path := branch_segment p.pc site (prior.keeps_code (loaded_authority c .wrapper) c.wrapperLoaded)
    p.live (branch_grants c i s p.pc p.sp)
  rwa [branch_effect sha base i s p.live p.pc (child_target c)] at path

structure Stage {sha : Bool} {base : Val} (c : Call sha base) (i : Fin 3) (before : Cpu) where
  input : Crypto.BlsFp2SubStandard.X86_64.Call sha (childBase sha base)
  placed : input.cpu = before
  authorities : input.authority = clipped c
  head : List Event
  low : List Event
  mid : List Event
  high : List Event
  tail : List Event
  run : Crypto.BlsFp2SubStandard.X86_64.Run input head low mid high tail

def Stage.events {sha : Bool} {base : Val} {c : Call sha base} {i s} (stage : Stage c i s) : List Event :=
  Crypto.BlsFp2SubStandard.X86_64.events stage.input stage.head stage.low stage.mid stage.high stage.tail

def Stage.out {sha : Bool} {base : Val} {c : Call sha base} {i s} (stage : Stage c i s) : Cpu :=
  Crypto.BlsFp2SubStandard.X86_64.native sha (childBase sha base) stage.input.cpu

theorem Stage.path {sha : Bool} {base : Val} {c : Call sha base} {i s} (stage : Stage c i s) :
    LinkedReplay (family sha base) (clipped c) s stage.events stage.out := by
  have run := widen (child_path (stage.run.before_tail.append stage.run.tail))
    (Crypto.BlsFp2SubStandard.X86_64.clipped_subset stage.input)
  rw [stage.authorities, stage.placed] at run
  simpa only [Stage.events, Stage.out, Crypto.BlsFp2SubStandard.X86_64.events, stage.placed] using run

theorem make_stage {sha : Bool} {base : Val} {c : Call sha base} {i s events}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu events s) (h : Ready c i s) :
    ∃ stage : Stage c i s, stage.input = child_call prior h := by
  obtain ⟨front, low, middle, high, tail, route⟩ :=
    Crypto.BlsFp2SubStandard.X86_64.build_run (child_call prior h)
  exact ⟨⟨_, rfl, rfl, front, low, middle, high, tail, route⟩, rfl⟩

theorem Stage.result {sha : Bool} {base : Val} {c : Call sha base} {i s} (stage : Stage c i s) :
    Crypto.BlsFp2SubStandard.X86_64.VerifiedResult stage.input stage.out :=
  stage.run.verified_result stage.out.mem (KeepsBorrowed.refl _ _)

theorem Stage.unchanged {sha : Bool} {base : Val} {c : Call sha base} {i s} (stage : Stage c i s)
    {p : Val} (work : ¬ (Crypto.BlsFp2SubStandard.X86_64.frame s).Contains p)
    (out : ¬ (Crypto.BlsFp2SubStandard.X86_64.dst s).Contains p) :
    stage.out.mem.read p = s.mem.read p := by
  have run := stage.run.before_tail.append stage.run.tail
  have same := run.keeps_unwritable p (fun wr => wr.2.elim
    (fun hit => work (stage.placed ▸ hit)) (fun hit => out (stage.placed ▸ hit)))
  exact same.trans (congrArg (fun st : Cpu => st.mem.read p) stage.placed)

end Crypto.BlsFp6SubStandard.X86_64
