import Proofs.BlsFp6MulVStandard.RISCVFragments

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp2MulNrStandard.RISCV64 (constants)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded run_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.Poly1305.RISCV64 (callerLeave)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

set_option maxRecDepth 18000

def stack (s : CPU) : Region := ⟨s.reg 2#5 - 240#64, 240⟩
def fp2Frame (s : CPU) := slice (stack s) 0 32
def scratch (s : CPU) := slice (stack s) 32 96
def frame (s : CPU) := slice (stack s) 128 112

structure Permissions (s t : CPU) : Prop where
  input : ReadWindow (fullRegion (RISCV64.input s)) t.mem
  output : WriteWindow (fullRegion (RISCV64.output s)) t.mem
  table : ∀ hi, ReadWindow (constants (child s) hi) t.mem
  stackRead : ReadWindow (stack s) t.mem
  stackWrite : WriteWindow (stack s) t.mem

theorem Path.keeps_permissions {s curr out : CPU} {events : List (List Access)}
    (path : Path s curr events out) (p : Permissions s curr) : Permissions s out :=
  ⟨fun o a f => path.keeps_grant _ (p.input o a f),
    fun o a f => path.keeps_grant _ (p.output o a f),
    fun h o a f => path.keeps_grant _ (p.table h o a f),
    fun o a f => path.keeps_grant _ (p.stackRead o a f),
    fun o a f => path.keeps_grant _ (p.stackWrite o a f)⟩

theorem allocate_effect (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = temporary s := by
  constructor
  · rfl
  · change (s.put 2#5 (s.reg 2#5 + -208#64)).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    simp [temporary, BitVec.sub_eq_add_neg]

private theorem temporary_start (s : CPU) : temporary s = (stack s).base + 32#64 := by
  simp only [temporary, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem stack_writes {s curr : CPU} (allowed : Permissions s curr) (sp : curr.reg 2#5 = temporary s) :
    SizedWindows 208 [] [2] curr := by
  refine ⟨by simp, ?_⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [sp, temporary_start, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
  exact allowed.stackWrite _ (by omega) (by change 32+off+8 ≤ 240; omega)

private theorem stack_reads {s curr : CPU} (allowed : Permissions s curr) (sp : curr.reg 2#5 = temporary s) :
    SizedWindows 208 [2] [] curr := by
  refine ⟨?_, by simp⟩
  intro r member off aligned room
  have rSP : r = 2#5 := by simpa using member
  subst r
  rw [sp, temporary_start, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add]
  exact allowed.stackRead _ (by omega) (by change 32+off+8 ≤ 240; omega)

theorem start_path (s : CPU) (placed : Placed s s) (allowed : Permissions s s) :
    Path s s (observations prepare s) (entered s) := by
  have entry : s.pc = Image.addr s .wrapper + BitVec.ofNat 64 0 := by simp [Image.addr]
  have reserve := Path.one placed .wrapper wrapper_cert.1.1 entry (no_windows wrapper_cert.1.2)
  have allocated := allocate_effect s
  have spill := Path.one (reserve.keeps_placed placed) .wrapper wrapper_cert.2.1.1 allocated.1
    (sized_phase_grants (stack_writes (reserve.keeps_permissions allowed) allocated.2) wrapper_cert.2.1.2)
  unfold entered
  rw [show prepare = allocate ++ saveAndPrepare by decide +kernel, observations_append, run_append]
  exact reserve.append spill

theorem end_path {s curr : CPU} (placed : Placed s curr) (allowed : Permissions s curr)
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
theorem call_path (s : CPU) (placed : Placed s (entered s)) :
    Path s (entered s) (observations [branch] (entered s)) (child s) :=
  Path.one placed .wrapper wrapper_cert.2.2.1.1 (entered_effect s).pc (no_windows wrapper_cert.2.2.1.2)

end Crypto.BlsFp6MulVStandard.RISCV64
