import Proofs.BlsMillerDouble.RISCVPrepare
import Proofs.BlsMiller.RISCVResources
import Proofs.ModularAdd.RISCVAccess
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.BlsMiller (Stage Layout)
open Crypto.BlsMiller.RISCV64 (Path Placed)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked publicPath sized_phase_grants sized_phase_public)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def prelude (stage : Stage) (site : Nat) : List Crypto.AES128CTR.RISCV64.Op :=
  ((arguments stage ++ [call stage site]).map .core)

theorem prelude_run (stage : Stage) (site : Nat) (s : CPU) :
    runDecoded (prelude stage site) s = entered stage site s := by
  unfold prelude
  rw [run_core, Crypto.Poly1305.RISCV64.execute_append]
  rfl

theorem prelude_checked (stage : Stage) (site : Nat) :
    sizedPhaseChecked 0 [] [] (prelude stage site) = true ∧
    publicPath (prelude stage site) = true ∧
    (prelude stage site).all (fun op => op.registerTarget.any
      (fun r => [1#5,10#5,11#5,12#5].contains r)) = true := by
  obtain ⟨op,a,b,d⟩ := stage
  cases op <;>
    simp only [prelude, arguments, address, ptr, List.cons_append, List.nil_append] <;>
    repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

theorem prelude_preserves (stage : Stage) (site : Nat) (s : CPU)
    (r : Reg) (safe : r ∉ [1#5,10#5,11#5,12#5]) : (entered stage site s).reg r = s.reg r := by
  rw [← prelude_run]
  apply run_keeps_register
  intro op seen h
  have check := List.all_eq_true.mp (prelude_checked stage site).2.2 op seen
  rw [h] at check
  exact safe (by simpa only [Option.any_some, List.contains_iff_mem] using check)

theorem prelude_public (stage : Stage) (site : Nat) {s t : CPU} (pc : s.pc = t.pc) :
    observations (prelude stage site) s = observations (prelude stage site) t :=
  sized_phase_public (prelude_checked stage site).1 (prelude_checked stage site).2.1 pc (show ∀ r ∈ ([] : List Reg), s.reg r = t.reg r by simp)

theorem prelude_path {start s : CPU} {off site : Nat} {stage : Stage}
    (placed : Placed false start s) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (grant : schedule.grant off stage site = true)
    (addr : (prepared stage s).pc = start.pc + BitVec.ofNat 64 site) :
    Path false start s (observations (prelude stage site) s) (entered stage site s) ∧
    ((entered stage site s).reg 1).toNat % 2 = 0 := by
  simp only [schedule,Bool.and_eq_true,beq_iff_eq] at grant
  have image := placed.even .wrapperCode
  change start.pc.toNat % 2 = 0 at image
  have link := grant.1.2
  have path := Path.one placed .wrapperCode (off := off) (ops := prelude stage site)
    grant.2 pc (sized_phase_grants ⟨by simp,by simp⟩ (prelude_checked stage site).1)
  rw [prelude_run] at path
  refine ⟨path,?_⟩
  rw [(call_effect start.pc stage site s addr).2.1, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, image,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

#print axioms prelude_run
#print axioms prelude_checked
#print axioms prelude_preserves
#print axioms prelude_public
#print axioms prelude_path

end Crypto.BlsMillerDouble.RISCV64
