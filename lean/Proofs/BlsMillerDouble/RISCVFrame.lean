import Proofs.BlsMiller.RISCVFrame
import Proofs.BlsMillerDouble.RISCVCode
import Proofs.BlsG2Double.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.BlsMiller.RISCV64 (Context Path)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants sized_phase_public)
open Crypto.AES128CTR.RISCV64 (DataGrants observations observations_append data_grants_append
  run_core linear_run_pc runDecoded)

abbrev captureOps : List Crypto.AES128CTR.RISCV64.Op := capture.map .core
abbrev releaseOps : List Crypto.AES128CTR.RISCV64.Op := release.map .core
private def alloc : Crypto.AES128CTR.RISCV64.Op := .core (scalar (.addi 2 2 (-816#64)) 4)
private def setup := captureOps.drop 1
private def reload := releaseOps.take 6
private def finish := releaseOps.drop 6

private theorem allocated (s : CPU) : (alloc.step s).reg 2 = (locations s).work := by
  change ((s.advance 4).put 2#5 (s.reg 2 + (-816#64))).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put,if_neg (by decide : (2#5 : Reg) ≠ 0),if_pos rfl]
  rw [← BitVec.sub_eq_add_neg]
  rfl

theorem capture_path {s : CPU} (c : Context false s (locations s) 816 s) :
    Path false s s (observations captureOps s) (execute capture s) := by
  have right : DataGrants setup (alloc.step s) :=
    sized_phase_grants (c.allocate (by decide) (allocated s) rfl) (by decide +kernel)
  have inputs : DataGrants captureOps s := ⟨rfl,right⟩
  have zero : s.pc = s.pc + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have path := Path.one c.placed .wrapperCode (off := 0) (ops := captureOps) capture_code zero inputs
  rw [captureOps,run_core] at path
  exact path

theorem release_path {start s : CPU} (c : Context false start (locations start) 816 s)
    (sp : s.reg 2 = (locations start).work) (pc : s.pc = start.pc + 512#64) :
    Path false start s (observations releaseOps s) (execute release s) := by
  have right : DataGrants reload s := sized_phase_grants (c.reload (by decide) sp) (by decide +kernel)
  have inputs : DataGrants releaseOps s := by
    rw [show releaseOps = reload ++ finish from rfl]
    exact (data_grants_append _ _ _).mpr ⟨right,⟨rfl,rfl,trivial⟩⟩
  have path := Path.one c.placed .wrapperCode (off := 512) (ops := releaseOps)
    exact_fragments.2.2.2.2.2.2 pc inputs
  rw [releaseOps,run_core] at path
  exact path

theorem capture_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations captureOps s = observations captureOps t := by
  have initial : observations [alloc] s = observations [alloc] t :=
    sized_phase_public (extent := 0) (read := []) (write := []) (by decide +kernel)
      (by decide +kernel) pc (show ∀ r ∈ ([] : List Reg), s.reg r = t.reg r by simp)
  have next : (alloc.step s).pc = (alloc.step t).pc :=
    congrArg (fun a => a + 4#64) pc
  have rest : observations setup (alloc.step s) = observations setup (alloc.step t) := by
    apply sized_phase_public (extent := 816) (read := []) (write := [2#5]) (by decide +kernel)
      (by decide +kernel) next
    intro r h
    have eq : r = 2 := List.mem_singleton.mp h
    rw [eq,allocated,allocated]
    exact congrArg (fun a => a - 816#64) sp
  rw [show captureOps = [alloc] ++ setup from rfl,observations_append,observations_append]
  exact congrArg₂ List.append initial rest

theorem release_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations releaseOps s = observations releaseOps t := by
  have front : observations reload s = observations reload t := by
    apply sized_phase_public (extent := 816) (read := [2#5]) (write := []) (by decide +kernel)
      (by decide +kernel) pc
    intro r h
    have eq : r = 2 := List.mem_singleton.mp h
    rw [eq,sp]
  have next : (runDecoded reload s).pc = (runDecoded reload t).pc := by
    rw [linear_run_pc _ _ (by decide +kernel),linear_run_pc _ _ (by decide +kernel),pc]
  have rest : observations finish (runDecoded reload s) = observations finish (runDecoded reload t) :=
    sized_phase_public (extent := 0) (read := []) (write := []) (by decide +kernel)
      (by decide +kernel) next (show ∀ r ∈ ([] : List Reg), (runDecoded reload s).reg r =
        (runDecoded reload t).reg r by simp)
  rw [show releaseOps = reload ++ finish from rfl,observations_append,observations_append]
  exact congrArg₂ List.append front rest

#print axioms capture_path
#print axioms release_path
#print axioms capture_public
#print axioms release_public

end Crypto.BlsMillerDouble.RISCV64
