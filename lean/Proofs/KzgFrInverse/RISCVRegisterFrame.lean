import Proofs.KzgFrInverse.RISCVFragments
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private theorem stable_register_sites (routine : Routine) :
    (routine.bytes.all fun word =>
      (decodeChunk word).any (fun op => op.registerTarget != some (3#5 : Reg) && op.registerTarget != some (4#5 : Reg))) = true := by
  cases routine <;> decide +kernel

private theorem no_target {base : Addr} {s : CPU} {routine : Routine} {op : Op}
    (loaded : LinkedCodeLoaded base s.mem) (fetched : routine.fetch base s = some op) :
    op.registerTarget ≠ some (3#5 : Reg) ∧ op.registerTarget ≠ some (4#5 : Reg) := by
  let off := (s.pc - routine.address base).toNat
  have position : s.pc = routine.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have inside : off < 2 ^ 64 := (s.pc - routine.address base).isLt
  obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
  have same : expected = op := Option.some.inj ((routine.fetch_loaded loaded position inside parsed).symm.trans fetched)
  subst expected
  obtain ⟨site⟩ := routine.decoded_bytes parsed
  have member : site.bytes ∈ routine.bytes := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have allowed := List.all_eq_true.mp (stable_register_sites routine) _ member
  rw [site.decoded] at allowed
  simp only [Option.any, Bool.and_eq_true] at allowed
  constructor
  · intro forbidden
    simp [forbidden] at allowed
  · intro forbidden
    simp [forbidden] at allowed

theorem LinkedReplay.keeps_global_registers {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : LinkedReplay base s events t) (loaded : LinkedCodeLoaded base s.mem) :
    t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | @step s t r op trace fetched grants _ ih =>
    have stable := no_target loaded fetched
    obtain ⟨gp, tp⟩ := ih (loaded.after_step grants)
    exact ⟨gp.trans (op.keeps_register s _ stable.1), tp.trans (op.keeps_register s _ stable.2)⟩

end Crypto.Kzg.FrInverse.RISCV64
