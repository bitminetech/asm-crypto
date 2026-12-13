import Proofs.BlsFp6SubStandard.RISCVResources
import Proofs.BlsFp2SubStandard.RISCVStages

namespace Crypto.BlsFp6SubStandard.RISCV64
set_option maxRecDepth 8192

open Crypto.RISCV64 (CPU Reg reg_put)
open Crypto.X25519.Add (Word)
open Crypto.AES128CTR.RISCV64 (Op)

def callOffset (i : Fin 3) : Nat := 16 + 16 * i.val
def resume (base : Word) (i : Fin 3) : Word := base + BitVec.ofNat 64 (callOffset i + 4)

def invoked (base : Word) (i : Fin 3) (s : CPU) : CPU :=
  {s.put 1#5 (resume base i) with pc := childBase base}

theorem branch_effect (base : Word) (i : Fin 3) (s : CPU)
    (atBranch : s.pc = base + BitVec.ofNat 64 (callOffset i)) :
    (branch (callOffset i)).step s = invoked base i s := by
  fin_cases i <;>
    simp [branch, callOffset, atBranch, invoked, resume, childBase, Image.riscvChildDelta, BitVec.add_assoc,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private theorem reg_pc (s : CPU) (pc : Word) (r : Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := by cases s; rfl

theorem branch_link (base : Word) (i : Fin 3) (s : CPU) :
    (invoked base i s).reg 1#5 = resume base i := by
  unfold invoked
  rw [reg_pc, reg_put]
  simp

theorem branch_preserves_reg (base : Word) (i : Fin 3) (s : CPU) (r : Reg) (other : r ≠ 1#5) :
    (invoked base i s).reg r = s.reg r := by
  unfold invoked
  rw [reg_pc, reg_put]
  by_cases isZero : r = 0#5
  · simp [isZero, Crypto.RISCV64.CPU.reg]
  · simp [isZero, other]


open Crypto.Baseline
open Crypto.RISCV64 (Access Addr)
open Crypto.BlsFp2SubStandard.RISCV64 (enter leave entered returned allocate save restore ret
  enter_parts leave_parts enter_effect leave_effect allocated no_windows)
open Crypto.AES128CTR.RISCV64 (observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

theorem branch_path {s t : CPU} (i : Fin 3) (p : Placed s t)
    (pc : t.pc = s.pc + BitVec.ofNat 64 (callOffset i)) :
    Path s t (observations [branch (callOffset i)] t) (invoked s.pc i t) := by
  have verified : checkFragment Image.riscvInstructions (callOffset i) [branch (callOffset i)] = true := by
    fin_cases i <;> decide +kernel
  have quiet : sizedPhaseChecked 32 [] [] [branch (callOffset i)] = true := by fin_cases i <;> decide +kernel
  have run := Path.one p .caller verified pc (no_windows quiet)
  change Path s t _ ((branch (callOffset i)).step t) at run
  rwa [branch_effect _ _ _ pc] at run

theorem Path.keeps_permission {s t u : CPU} {events : List (List Access)} (path : Path s t events u)
    (access : Access) (granted : access.permitted t.mem = true) : access.permitted u.mem = true := by
  induction path with
  | nil => exact granted
  | segment _ head _ ih => exact ih (keeps_grant head access granted)

theorem upper_base (s : CPU) : (upper s).base = s.reg 2#5 - 32#64 := by
  unfold upper stack regionSlice
  change s.reg 2#5 - 64#64 + 32#64 = _
  bv_omega

theorem upper_aligned {base : Addr} (c : Resources base) : (upper c.cpu).base.toNat % 8 = 0 := by
  have low := alignedFrame c
  change ((stack c.cpu).base + 32#64).toNat % 8 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
  change (((stack c.cpu).base.toNat % 8) + (32 % 8)) % 8 = 0
  omega

theorem entry_path {base : Addr} (c : Resources base) :
    Path c.cpu c.cpu (observations enter c.cpu) (entered c.cpu) := by
  let s := c.cpu
  have pc : s.pc = ImageId.addr s .caller + BitVec.ofNat 64 0 := by simp [ImageId.addr]
  have first := Path.one c.placed .caller
    (show checkFragment Image.riscvInstructions 0 allocate = true by decide +kernel) pc
    (no_windows (show sizedPhaseChecked 32 [] [] allocate = true by decide +kernel))
  have w : SizedWindows 32 [] [2] (runDecoded allocate s) := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned fits
    have eq : r = 2#5 := by simpa using member
    subst r
    have address : (runDecoded allocate s).reg 2#5 = (upper s).base := by
      rw [(allocated s).2, upper_base]
      rfl
    rw [address]
    apply first.keeps_permission
    apply write_grant (m := s.mem) (regionSlice_valid _ 32 32 c.stackReadable.extent
      (by change 64 ≤ 64; decide)) _ (upper_aligned c) off aligned fits
    intro p hit
    exact c.writeStack p (Crypto.HMACSHA256.regionSlice_inside _ 32 32 c.stackReadable.extent
      (by change 64 ≤ 64; decide) p hit)
  have second := Path.one (first.keeps_placed c.placed) .caller
    (show checkFragment Image.riscvInstructions 2 save = true by decide +kernel) (allocated s).1
    (sized_phase_grants w (show sizedPhaseChecked 32 [] [2] save = true by decide +kernel))
  rw [← enter_effect, enter_parts, run_append, observations_append]
  exact first.append second

theorem exit_path {base : Addr} (c : Resources base) {t : CPU} {events}
    (prior : Path c.cpu c.cpu events t) (pc : t.pc = resume c.cpu.pc 2)
    (sp : t.reg 2#5 = (upper c.cpu).base) : Path c.cpu t (observations leave t) (returned t) := by
  have w : SizedWindows 32 [2] [] t := by
    refine ⟨?_, by simp⟩
    intro r member off aligned fits
    have eq : r = 2#5 := by simpa using member
    subst r
    rw [sp]
    apply prior.keeps_permission
    have access : Crypto.BlsFpSub.RISCV64.Standard.Readable (upper c.cpu) c.cpu.mem := by
      refine ⟨regionSlice_valid _ 32 32 c.stackReadable.extent (by change 64 ≤ 64; decide), ?_⟩
      intro p hit
      exact c.stackReadable.read p (Crypto.HMACSHA256.regionSlice_inside _ 32 32 c.stackReadable.extent
        (by change 64 ≤ 64; decide) p hit)
    exact read_grant access (upper_aligned c) off aligned fits
  have placed := prior.keeps_placed c.placed
  have first := Path.one placed .caller
    (show checkFragment Image.riscvInstructions 52 restore = true by decide +kernel) pc
    (sized_phase_grants w (show sizedPhaseChecked 32 [2] [] restore = true by decide +kernel))
  have retPC : (runDecoded restore t).pc = c.cpu.pc + BitVec.ofNat 64 60 := by
    rw [linear_run_pc restore t (by decide +kernel), pc, resume, BitVec.add_assoc]
    rfl
  have second := Path.one (first.keeps_placed placed) .caller
    (show checkFragment Image.riscvInstructions 60 ret = true by decide +kernel) retPC
    (no_windows (show sizedPhaseChecked 32 [] [] ret = true by decide +kernel))
  rw [← leave_effect, leave_parts, run_append, observations_append]
  exact first.append second

end Crypto.BlsFp6SubStandard.RISCV64
