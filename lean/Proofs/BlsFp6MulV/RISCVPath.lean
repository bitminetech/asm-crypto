import Proofs.BlsFp6MulV.RISCVReturn

namespace Crypto.BlsFp6MulV.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

set_option maxRecDepth 18000

theorem allocate_effect (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = temporary s := by
  constructor
  · rfl
  · change (s.put 2#5 (s.reg 2#5 + -208#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    simp [temporary, BitVec.sub_eq_add_neg]

private theorem temporary_start (s : CPU) : temporary s = (stack s).base + 160#64 := (local_base s).symm

private theorem stack_writes {s curr : CPU} (allowed : Permissions s curr) (sp : curr.reg 2#5 = temporary s) :
    SizedWindows 208 [] [2] curr := by
  refine ⟨by simp, ?_⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [sp, temporary_start, BitVec.add_assoc, ← show BitVec.ofNat 64 160 = 160#64 from rfl, ← BitVec.ofNat_add]
  exact allowed.stackWrite _ (by omega) (by change 160+off+8 ≤ 368; omega)

private theorem stack_reads {s curr : CPU} (allowed : Permissions s curr) (sp : curr.reg 2#5 = temporary s) :
    SizedWindows 208 [2] [] curr := by
  refine ⟨?_, by simp⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [sp, temporary_start, BitVec.add_assoc, ← show BitVec.ofNat 64 160 = 160#64 from rfl, ← BitVec.ofNat_add]
  exact allowed.stackRead _ (by omega) (by change 160+off+8 ≤ 368; omega)

private theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations prepare s) (entered s) := by
  have entry : s.pc = Image.addr s .wrapper + BitVec.ofNat 64 0 := by simp [Image.addr]
  have reserve := Path.one placed .wrapper wrapper_cert.1.1 entry (no_windows wrapper_cert.1.2)
  have allocated := allocate_effect s
  have spill := Path.one (reserve.keeps_placed placed) .wrapper wrapper_cert.2.1.1 allocated.1
    (sized_phase_grants (stack_writes (reserve.keeps_permissions allowed) allocated.2) wrapper_cert.2.1.2)
  unfold entered
  rw [show prepare = allocate ++ saveAndPrepare by decide +kernel, observations_append, run_append]
  exact reserve.append spill

private theorem end_path {s curr : CPU} (placed : Placed s curr) (allowed : Permissions s curr)
    (pc : curr.pc = s.pc + 120#64) (sp : curr.reg 2#5 = temporary s) :
    Path s curr (observations ((callerLeave 96).map Op.core) curr) (runDecoded ((callerLeave 96).map Op.core) curr) := by
  have body := Path.one placed .wrapper wrapper_cert.2.2.2.1.1 pc
    (sized_phase_grants (stack_reads allowed sp) wrapper_cert.2.2.2.1.2)
  have ret : (runDecoded restoreSlots curr).pc = s.pc + 146#64 := by
    rw [linear_run_pc restoreSlots curr (by decide +kernel), pc, BitVec.add_assoc]; rfl
  have tail := Path.one (body.keeps_placed placed) .wrapper wrapper_cert.2.2.2.2.1 ret
    (no_windows wrapper_cert.2.2.2.2.2)
  rw [show (callerLeave 96).map Op.core = restoreSlots ++ finish by decide +kernel, observations_append, run_append]
  exact body.append tail

def observation (s : CPU) : List (List Access) :=
  observations prepare s ++ observations [call] (entered s) ++ Crypto.BlsFp2MulNr.RISCV64.observation (child s) ++
    Phase.high.events (afterChild s) ++ Phase.middle.events (afterHigh s) ++ Phase.low.events (afterMiddle s) ++
    observations ((callerLeave 96).map Op.core) (afterCopy s)

structure Run (s : CPU) : Prop where
  path : Path s s (observation s) (complete s)
  child : ChildExecution s
  rotation : Rotation s
  abi : ABI s

set_option maxHeartbeats 6000000 in
theorem run (s : CPU) (b : Boundary s) (placed : Placed s s) (allowed : Permissions s s) : Run s := by
  have prep := entered_effect s
  have start := start_path s placed allowed
  have called := Path.one (start.keeps_placed placed) .wrapper wrapper_cert.2.2.1.1 prep.pc
    (no_windows wrapper_cert.2.2.1.2)
  have childPlaced : Placed s (child s) := called.keeps_placed (start.keeps_placed placed)
  have childAllowed : Permissions s (child s) := called.keeps_permissions (start.keeps_permissions allowed)
  have c := child_effect s b prep childPlaced childAllowed
  have afterPlaced := c.path.keeps_placed childPlaced
  have afterPerm := c.path.keeps_permissions childAllowed
  have rotate := rotation_effect s b c afterPlaced afterPerm
  have ending := end_path (rotate.path.keeps_placed afterPlaced) (rotate.path.keeps_permissions afterPerm)
    rotate.cursor rotate.stack
  have ret := serial_abi s b c rotate
  refine ⟨?_, c, rotate, ret⟩
  simpa only [observation, List.append_assoc] using start.append (called.append (c.path.append (rotate.path.append ending)))

end Crypto.BlsFp6MulV.RISCV64
