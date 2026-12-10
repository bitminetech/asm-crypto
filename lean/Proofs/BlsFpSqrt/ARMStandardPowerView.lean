import Proofs.BlsFpSqrt.ARMStandardPowerAvailable
import Proofs.BlsFpPow.ARMStandardSerial
import Proofs.BlsFpSqrt.ARMStandardView
namespace Crypto.BlsFpSqrt.ARM64.Standard
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpPow.ARM64.Standard (wrapperArea productArea)
open Classical

theorem child_input {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry c.cpu) = inputArea c.cpu := by
  unfold Crypto.BlsFpPow.ARM64.Standard.inputArea
  rw [(power_entry c.cpu c.pc).input]
  rfl

theorem child_output {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu) = candidateArea c.cpu := by
  unfold Crypto.BlsFpPow.ARM64.Standard.outputArea
  rw [(power_entry c.cpu c.pc).output, ← candidate_base]
  rfl

theorem child_exponent {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (poweredEntry c.cpu) = exponentArea base := by
  unfold Crypto.BlsFpPow.ARM64.Standard.exponentArea exponentArea
  rw [(power_entry c.cpu c.pc).exponent]

theorem child_pool (base : Address) : Crypto.BlsFpPow.ARM64.Standard.poolArea (powAt base) = modulusArea base := by
  unfold Crypto.BlsFpPow.ARM64.Standard.poolArea modulusArea
  rw [nested_product_address]

theorem child_code (base : Address) (p : Address) :
    Crypto.BlsFpPow.ARM64.Standard.codeMember (powAt base) p → codeMember base p := by
  intro found
  rcases found with power | multiply
  · exact ⟨.power, power⟩
  · refine ⟨.multiply, ?_⟩
    simpa only [Crypto.BlsFpPow.ARM64.Standard.productArea, nested_product_address] using multiply

theorem child_exclusive {base : Address} (c : Invocation base) (p : Address)
    (owns : (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (poweredEntry c.cpu)).exclusive p) :
    (frame c.cpu).Contains p := by
  change (Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu)).Contains p at owns
  rw [child_output c, child_frame c] at owns
  exact owns.elim (candidate_inside c) (child_inside c)

theorem child_live_stack {base : Address} (c : Invocation base) :
    (poweredEntry c.cpu).spAligned = true := by
  have top := aligned_candidate c
  change (((poweredEntry c.cpu).sp &&& 15#64) == 0#64) = true
  rw [(power_entry c.cpu c.pc).stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change (candidateAt c.cpu).toNat &&& (2 ^ 4 - 1) = 0
  rwa [Nat.and_two_pow_sub_one_eq_mod]

def powerScope (base : Address) (s : State) : BorrowScope :=
  Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (poweredEntry s)

noncomputable def narrowedPower (base : Address) (s : State) : State :=
  view (powerScope base s) (poweredEntry s)

theorem view_input_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.inputArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x0)

theorem view_output_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.outputArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x2)

theorem view_exponent_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.exponentArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x1)

theorem view_full_stack (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.fullStack (view sc s) = Crypto.BlsFpPow.ARM64.fullStack s :=
  congrArg (fun p : Address => (⟨p - 944#64, Crypto.BlsFpPow.ARM64.stackBytes⟩ : Region)) (view_sp sc s)

theorem narrow_input (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry s) := view_input_area _ _

theorem narrow_output (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry s) := view_output_area _ _

theorem narrow_exponent (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.exponentArea (poweredEntry s) := view_exponent_area _ _

theorem narrow_stack (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.fullStack (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.fullStack (poweredEntry s) := view_full_stack _ _

theorem narrow_sp (base : Address) (s : State) :
    (narrowedPower base s).sp = (poweredEntry s).sp := view_sp _ _

theorem narrow_reg (base : Address) (s : State) (r : Reg) :
    (narrowedPower base s).readReg64 r = (poweredEntry s).readReg64 r := view_reg _ _ _

theorem narrow_mem (base : Address) (s : State) :
    (narrowedPower base s).mem = restrictMem (powerScope base s) (poweredEntry s).mem := view_mem _ _

theorem mask_word (sc : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem sc m) p = readWords m p := by simp only [readWords, restricted_read64]

theorem mask_read (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (inside : sc.protected p) :
    (restrictMem sc m).canRead p 1 = m.canRead p 1 := by
  apply restricted_read
  intro i h
  have only : i = 0 := by omega
  subst i
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside

theorem mask_write (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (inside : sc.exclusive p) :
    (restrictMem sc m).canWrite p 1 = m.canWrite p 1 := by
  apply restricted_write
  intro i h
  have only : i = 0 := by omega
  subst i
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside

theorem projected_word (base : Address) (s : State) (p : Address) :
    readWords (narrowedPower base s).mem p = readWords (poweredEntry s).mem p := mask_word _ _ _

theorem mask_rx_cell (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (held : sc.protected p)
    (rx : m.perm p = some Perm.rx) : (restrictMem sc m).cells p = m.cells p := by
  cases cell : m.cells p with
  | none => simp [Arm64.Memory.perm, cell] at rx
  | some pair =>
    obtain ⟨raw, byte⟩ := pair
    cases raw with
    | none => simp [Arm64.Memory.perm, cell] at rx
    | some flags =>
      have noWrite : flags.w = false := by
        have eq : flags.rwx = Perm.rx := by simpa only [Arm64.Memory.perm, cell, Option.some.injEq] using rx
        exact congrArg Perm.w eq
      obtain ⟨r, w, x, lazy, anon⟩ := flags
      change w = false at noWrite
      subst w
      simp [restrictMem, restrictPerm, cell, held]

theorem narrow_code {sc : BorrowScope} {prog : Program} {m : Arm64.Memory}
    (image : prog.CodeLoaded m)
    (held : ∀ i < prog.code.length, sc.protected (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded (restrictMem sc m) := by
  obtain ⟨aligned, valid, bytes⟩ := codeLoaded_iff.mp image
  apply codeLoaded_iff.mpr
  refine ⟨aligned, valid, ?_⟩
  intro i hi
  have old := bytes i hi
  have same := mask_rx_cell sc m _ (held i hi) old.2.1
  refine ⟨(restricted_read8 _ _ _).trans old.1, ?_, ?_⟩
  · simpa only [Arm64.Memory.perm, same] using old.2.1
  · simpa only [Arm64.Memory.isLazyFree, same] using old.2.2


end Crypto.BlsFpSqrt.ARM64.Standard
