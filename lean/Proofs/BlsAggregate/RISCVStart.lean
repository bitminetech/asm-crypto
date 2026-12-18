import Proofs.BlsAggregate.RISCVInitTrace
import Proofs.BlsAggregate.RISCVPrologue

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.P256.ModAdd.RISCV64.Linked (fragment_replay Replay)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op DataGrants run_permitted_after)

structure Resources (s : CPU) extends FinalResources s where
  one : literal s.mem (oneLiteral s.pc).base
  link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5
  saveWrite : ∀ j : Fin 13, (Access.write
    (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted s.mem = true
  saveRead : ∀ j : Fin 13, (Access.read
    (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val)) .double).permitted s.mem = true
  lo : (Access.read (listBase s + 8#64) .double).permitted s.mem = true
  hi : (Access.read (listBase s + 16#64) .double).permitted s.mem = true
  pool : ∀ n < 6, (Access.read (s.pc + 24608#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
  write : ∀ n < 36, (Access.write ((layoutAt s).low + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true

theorem Resources.capture_path (a : Resources o) :
    Captured o (afterCapture o) ∧ Walk o (observations capture o) (afterCapture o) := by
  have reach : Reached o o := Stable.refl o
  exact ⟨capture_effect o (intact o a.placed),.scalar a.code wrapper_sail_image
    (fragment_replay fragments.1 (by exact (BitVec.add_zero _).symm) a.code.loaded
      (reach.grants a.toLoopResources)
      (capture_grants o a.saveWrite (run_permitted_after saveCode o _ a.lo)
        (run_permitted_after saveCode o _ a.hi)))⟩

theorem Resources.advance (a : Resources o) (rs : Reached o s) (l : Captured o s)
    (ne : (header o).count ≠ 0) :
    Walk s (observations [firstSignature] s) (starting s) ∧
    InitPlace o.pc (layoutAt o).low 74 (starting s) := by
  have pos := l.pc
  rw [if_neg ne] at pos
  have x : Walk s (observations [firstSignature] s) (starting s) :=
    .scalar (rs.code a.toLoopResources) wrapper_sail_image
    (fragment_replay (off := 72) (ops := [firstSignature]) (by decide +kernel) pos
      (rs.code a.toLoopResources).loaded (rs.grants a.toLoopResources) ⟨rfl,trivial⟩)
  obtain ⟨_,_,_,sp,_,pc⟩ := first_effect s
  have rt := rs.more x
  refine ⟨x,?_,sp.trans l.stack,rt.code a.toLoopResources,rt.grants a.toLoopResources,
    init_grants o a.placed,fun n h => rt.keeps_access _ (a.pool n h),
    fun n h => rt.keeps_access _ (a.write n h)⟩
  rw [starting,pc,pos,BitVec.add_assoc];rfl

theorem InitPlace.select {sp : Addr} (a : InitPlace base sp 180 s) :
    Walk s (observations selectBuffers s) (execute selectBuffers s) := by
  exact .scalar a.code wrapper_sail_image
    (fragment_replay (off := 180) (ops := selectBuffers) (by decide +kernel) a.pc
      a.code.loaded a.grants (by apply DataGrants.no_memory;decide +kernel))

theorem start_pair (same : Public o b) (a : Resources o) (d : Resources b)
    (rs : Reached o s) (rt : Reached b t) (l : Captured o s) (r : Captured b t)
    (ne : (header o).count ≠ 0) :
    ∃ e, e.length ≤ 403 ∧ Walk s e (prepared s) ∧ Walk t e (prepared t) ∧
      RoundReady o 0 (entries o) G1.zero (prepared s) ∧ RoundReady b 0 (entries b) G1.zero (prepared t) := by
  have nz : (header b).count ≠ 0 := by rw [← same.layout];exact ne
  obtain ⟨x,hx⟩ := a.advance rs l ne
  obtain ⟨y,hy⟩ := d.advance rt r nz
  have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
  rw [← same.pc,← eq] at hy
  obtain ⟨e,n,u,v,f₁,f₂⟩ := init_pair hx hy
  have pc : s.pc = t.pc := by rw [l.pc,r.pc,same.pc,same.layout]
  have first : observations [firstSignature] s = observations [firstSignature] t := by
    change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
    rw [pc]
  have last : observations selectBuffers (initDone (starting s)) = observations selectBuffers (initDone (starting t)) := by
    rw [setup_units.2.2.2.2.2.2.2.2]
    change [[Access.fetch (initDone (starting s)).pc 2],[.fetch ((initDone (starting s)).pc+2#64) 4]] =
      [[Access.fetch (initDone (starting t)).pc 2],[.fetch ((initDone (starting t)).pc+2#64) 4]]
    rw [f₁.pc,f₂.pc]
  have z := f₂.select
  rw [← first] at y
  rw [← last] at z
  refine ⟨_,?_,(x.append u).append f₁.select,(y.append v).append z,
    .start a.placed a.one l (prepare_effect o s l ne a.placed),
    .start d.placed d.one r (prepare_effect b t r nz d.placed)⟩
  rw [List.length_append,List.length_append,observations_length,observations_length]
  change 1 + e.length + 2 ≤ 403
  omega

#print axioms Resources.capture_path
#print axioms Resources.advance
#print axioms InitPlace.select
#print axioms start_pair

end Crypto.BlsAggregate.RISCV64
