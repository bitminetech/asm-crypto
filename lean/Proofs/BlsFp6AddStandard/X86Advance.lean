import Proofs.BlsFp6AddStandard.X86Tail

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay DataGrants)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2AddStandard.X86_64 (entered enter spills)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.BlsFp2Add.X86_64 (remembered keepPointers)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

structure Pointers (c s : Cpu) : Prop where
  a : s.regs.get .rbx = (left c).base
  b : s.regs.get .rbp = (right c).base
  out : s.regs.get .r12 = (dst c).base

theorem entered_pointers (s : Cpu) : Pointers s (entered s) := by
  constructor <;> simp (config := {decide := true}) [entered, spills, saveRegister, remembered,
    left, right, dst, Regs.get_set_ne, Regs.get_set_same]

theorem invoke_pointers (sha : Bool) (base : Val) (i : Fin 3) {c s : Cpu}
    (p : Pointers c s) : Pointers c (invoked sha base i s) :=
  ⟨(branch_preserves_reg _ _ _ _ _ (by decide)).trans p.a,
    (branch_preserves_reg _ _ _ _ _ (by decide)).trans p.b,
    (branch_preserves_reg _ _ _ _ _ (by decide)).trans p.out⟩

theorem Stage.pointers {sha : Bool} {base : Val} {c : Call sha base} {i s}
    (stage : Stage c i s) (p : Pointers c.cpu s) : Pointers c.cpu stage.out := by
  have right (j : Fin 6) := (stage.result.saved j).trans
    (congrArg (fun st : Cpu => st.regs.get (savedReg j)) stage.placed)
  exact ⟨(right 0).trans p.a, (right 1).trans p.b, (right 2).trans p.out⟩

theorem Stage.position {sha : Bool} {base : Val} {c : Call sha base} {i s}
    (stage : Stage c i s) (ready : Ready c i s) :
    stage.out.rip = resume base i ∧ stage.out.regs.get .rsp = c.cpu.regs.get .rsp - 24#64 ∧
      stage.out.ms = none := by
  have ret := stage.result.returns
  have stack := stage.result.stack
  rw [stage.placed] at ret stack
  refine ⟨ret.trans ready.linkWord, stack.trans ?_, stage.result.live⟩
  rw [ready.stack]
  bv_omega

def width (i : Fin 3) : Nat := if i = 2 then 7 else 4

def argState (i : Fin 3) (s : Cpu) : Cpu :=
  let off := BitVec.ofNat 64 (offset i)
  { s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx + off)).set .rsi (s.regs.get .rbp + off)).set
      .rdx (s.regs.get .r12 + off)
    rip := s.rip + BitVec.ofNat 64 (3 * width i + 1) }

theorem args_effect (i : Fin 3) (s : Cpu) (live : s.ms = none) :
    execute (args (BitVec.ofNat 64 (offset i)) (width i)) s = argState i s := by
  fin_cases i <;>
    simp (config := {decide := true}) [args, argState, execute, width, offset,
      Crypto.BlsFp2Add.X86_64.lea_reg, live, Regs.get_set_ne, BitVec.add_assoc]
  all_goals rfl

theorem args_grants (i : Fin 3) (s : Cpu) (a : Authority) :
    DataGrants a (args (BitVec.ofNat 64 (offset i)) (width i)) s :=
  ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

theorem args_pointers (i : Fin 3) {c s : Cpu} (p : Pointers c s) : Pointers c (argState i s) := by
  constructor <;> simp (config := {decide := true}) [argState, Regs.get_set_ne, p.a, p.b, p.out]

theorem cross_position {sha : Bool} {base : Val} {c : Call sha base} {s : Cpu} (i : Fin 3)
    (nonfirst : i ≠ 0) (pc : s.rip = base + BitVec.ofNat 64 (if i = 1 then 18 else 36))
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) (live : s.ms = none)
    (p : Pointers c.cpu s) : Positioned c i (argState i s) := by
  refine ⟨?_, ?_, live, ?_, ?_, ?_⟩
  · fin_cases i
    · exact (nonfirst rfl).elim
    · simpa [argState, pc, width, callOffset, BitVec.add_assoc]
    · simpa [argState, pc, width, callOffset, BitVec.add_assoc]
  · simpa (config := {decide := true}) [argState, Regs.get_set_ne] using sp
  · simp (config := {decide := true}) [argState, Regs.get_set_same, Regs.get_set_ne,
      p.a, lane, Crypto.HMACSHA256.regionSlice]
  · simp (config := {decide := true}) [argState, Regs.get_set_same, Regs.get_set_ne,
      p.b, lane, Crypto.HMACSHA256.regionSlice]
  · simp (config := {decide := true}) [argState, Regs.get_set_same, Regs.get_set_ne,
      p.out, lane, Crypto.HMACSHA256.regionSlice]

theorem cross_segment {sha : Bool} {base : Val} {c : Call sha base} {s : Cpu} {events} (i : Fin 3)
    (nonfirst : i ≠ 0) (prior : LinkedReplay (family sha base) (clipped c) c.cpu events s)
    (pc : s.rip = base + BitVec.ofNat 64 (if i = 1 then 18 else 36)) (live : s.ms = none) :
    ∃ trace, Replay (bytes sha) base (clipped c) s (args (BitVec.ofNat 64 (offset i)) (width i))
          trace (argState i s) ∧
      LinkedReplay (family sha base) (clipped c) s trace (argState i s) := by
  have check : Crypto.P256.ModAdd.X86_64.checkFragment (bytes sha) (if i = 1 then 18 else 36)
      (args (BitVec.ofNat 64 (offset i)) (width i)) = true := by
    fin_cases i
    · exact (nonfirst rfl).elim
    · exact (fragments sha).2.2.1
    · exact (fragments sha).2.2.2.2.1
  obtain ⟨trace, replay, path⟩ := wrapper_segment check pc
    (prior.keeps_code (loaded_authority c .wrapper) c.wrapperLoaded)
    (wrapper_authority c) (args_grants i s _) (by rw [args_effect i s live]; exact live)
  rw [args_effect i s live] at replay path
  exact ⟨trace, replay, path⟩

end Crypto.BlsFp6AddStandard.X86_64
