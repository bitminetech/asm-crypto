import Proofs.BlsPsi.RISCVNormalizationStages
import Proofs.BlsPsi.RISCVRealCopyAdmission

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded observations observations_append run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.BlsFp2Mul.RISCV64 (loopTrace)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

theorem normalize_append {base : Addr} {s t u : CPU} {front tail}
    (a : Replay riscvInstructions base s front t) (b : Replay riscvInstructions base t tail u) :
    Replay riscvInstructions base s (front ++ tail) u := by
  induction a with
  | nil => exact b
  | step checked grants _ ih => exact .step checked grants (ih b)

def zeroEvents (pc dst : Addr) : List (List Access) :=
  [[.fetch pc 4,.write dst .double],[.fetch (pc+4#64) 2],
    [.fetch (pc+6#64) 2],[.fetch (pc+8#64) 4]]

def zeroSchedule (pc dst : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroSchedule pc dst n ++ zeroEvents pc (dst+BitVec.ofNat 64 (8*n))

private theorem zero_observations (s : CPU) : observations zeroLoop s = zeroEvents s.pc (s.reg 30) := by
  change [[Access.fetch s.pc 4,Access.write (s.reg 30+0#64) .double],
    [.fetch (s.advance 4).pc 2],[.fetch ((s.advance 4).advance 2).pc 2],
    [.fetch (((s.advance 4).advance 2).advance 2).pc 4]] = _
  simp only [zeroEvents,BitVec.add_zero,Crypto.RISCV64.pc_advance,BitVec.add_assoc]
  rfl

theorem zero_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+214#64)
    (rights : (Access.write (s.reg 30) .double).permitted s.mem = true) :
    Replay riscvInstructions base s (zeroEvents s.pc (s.reg 30)) (zeroStep s) := by
  have w : SizedWindows 8 [] [30] s := by
    refine ⟨by simp,?_⟩
    intro r h off _ fits
    have same : r = 30 := List.mem_singleton.mp h
    have z : off = 0 := by omega
    subst r; subst off
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using rights
  have granted : Crypto.AES128CTR.RISCV64.DataGrants zeroLoop s := by
    change Crypto.AES128CTR.RISCV64.DataGrants ([storeZero] ++ _) s
    rw [Crypto.AES128CTR.RISCV64.data_grants_append]
    refine ⟨sized_phase_grants w (by decide +kernel),?_⟩
    exact Crypto.AES128CTR.RISCV64.DataGrants.no_memory _ _ rfl
  have path := fragment_replay zero_loop_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper) granted
  rw [zero_observations] at path
  change Replay riscvInstructions base s _ (runDecoded zeroLoop s) at path
  rw [zeroLoop,run_append] at path
  exact path

attribute [local irreducible] clearMany in
theorem zero_many_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+214#64) (count : s.reg 7 = 6#64)
    (writes : ∀ i : Nat, i < 6 → (Access.write (s.reg 30 + BitVec.ofNat 64 (8 * i)) .double).permitted c.cpu.mem = true)
    (n : Nat) (fits : n ≤ 6) :
    Replay riscvInstructions base s (zeroSchedule s.pc (s.reg 30) n) (clearMany s n) := by
  induction n with
  | zero => rw [clearMany]; exact .nil _
  | succ n ih =>
    let mid := clearMany s n
    have prev := ih (by omega)
    have facts : Cleared s mid n := cleared_many s count n (by omega)
    have exactPC : mid.pc = s.pc := facts.pc.trans (if_neg (by omega))
    have granted : (Access.write (mid.reg 30) .double).permitted c.cpu.mem = true := by
      rw [facts.dst]; exact writes n (by omega)
    have path := zero_replay (ctx.advance prev) (exactPC.trans pc) ((ctx.advance prev).permission _ granted)
    rw [exactPC,facts.dst] at path
    rw [clearMany]
    exact normalize_append prev path

theorem initial_one_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+172#64) :
    Replay riscvInstructions base s (observations oneArguments s) (runDecoded oneArguments s) :=
  fragment_replay one_arguments_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) (by decide +kernel))

theorem initial_zero_replay {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (pc : s.pc = base+208#64) :
    Replay riscvInstructions base s (observations zeroArguments s) (runDecoded zeroArguments s) :=
  fragment_replay zero_arguments_checked pc (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper)
    (sized_phase_grants (⟨by simp,by simp⟩ : SizedWindows 400 [] [] s) (by decide +kernel))

end Crypto.BlsPsi.RISCV64
