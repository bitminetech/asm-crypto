import Proofs.P256PointLoad.RISCVStarted

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.Poly1305.RISCV64 (execute aligned_add)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

private theorem byte_read {r : Region} {m : Arm64.Memory}
    (valid : r.Valid) (granted : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (fits : off < r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .byte).permitted m = true := by
  have read := caller_region_read m r valid granted off 1 (by omega)
  simpa [Access.permitted, Width.bytes, Nat.mod_one] using read

theorem word_read {r : Region} {m : Arm64.Memory} (valid : r.Valid)
    (align : r.base.toNat % 8 = 0) (granted : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  have delta : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  have read := caller_region_read m r valid granted off 8 fits
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_add _ _ align delta, read⟩

private theorem input_events {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) (second : Bool) :
    ∀ a ∈ coordinateReads (s.reg 18) (inputOffset second), a.permitted s.mem = true := by
  have granted : ∀ p, (inputAt c.cpu).Contains p → s.mem.canRead p 1 = true :=
    fun p inside => engine.geometry.readable p 1 (c.readInput p inside)
  intro event eventInside
  unfold coordinateReads at eventInside
  obtain ⟨start, chunk, found⟩ := List.mem_flatMap.mp eventInside
  have bound : start + 8 ≤ 65 := by
    cases second <;> simp [inputOffset] at chunk <;> omega
  rcases List.mem_cons.mp found with rfl | rest
  · rw [engine.input]
    exact byte_read c.inputValid granted start (by change start < 65; omega)
  · obtain ⟨j, jt, rfl⟩ := List.mem_map.mp rest
    have small := List.mem_range.mp jt
    rw [engine.input, ← BitVec.ofNat_add]
    exact byte_read c.inputValid granted (start + (j + 1)) (by change start + (j + 1) < 65; omega)

private theorem modulus_events {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s) :
    ∀ a ∈ modulusReads (s.reg 27), a.permitted s.mem = true := by
  have granted : ∀ p, (tableAt base).Contains p → s.mem.canRead p 1 = true :=
    fun p inside => engine.geometry.readable p 1 (c.readConstants p inside)
  have table : modulusReads (s.reg 27) =
      ([0, 8, 16, 24] : List Nat).map (fun off => Access.read ((tableAt base).base + BitVec.ofNat 64 off) .double) := by
    rw [engine.pool]
    rfl
  rw [table]
  rintro a member
  obtain ⟨k, fits, rfl⟩ := List.mem_map.mp member
  have bound : ∀ n ∈ ([0, 8, 16, 24] : List Nat), n % 8 = 0 ∧ n + 8 ≤ 304 := by decide +kernel
  exact word_read c.tableValid c.tableAligned granted k (bound k fits).1 (bound k fits).2

theorem take_coordinate_observed {base : Addr} {c : Invocation base} {s : CPU}
    (engine : Engine c s) (second : Bool) (site : s.pc = base + BitVec.ofNat 64 (checkOffset second)) :
    Native c s (coordinateTrace second s) (execute (coordinatePath second) s) ∧
      Engine c (execute (coordinatePath second) s) ∧
      CheckedCoordinate (inputOffset second) (rejectOffset second) s (execute (coordinatePath second) s) := by
  have path := coordinate_observed second engine.geometry site (by
    intro a seen
    exact (List.mem_append.mp seen).elim (input_events engine second a) (modulus_events engine a))
  have effect := coordinate_path_effect second s
  refine ⟨path, ⟨path.keeps_geometry engine.geometry, effect.input.trans engine.input,
    effect.output.trans engine.output, effect.pool.trans engine.pool, effect.stack.trans engine.stack, ?_⟩, effect⟩
  intro p held
  rw [effect.memory]
  exact engine.saved p held

theorem take_coordinate {base : Addr} {c : Invocation base} {s : CPU}
    (engine : Engine c s) (second : Bool) (site : s.pc = base + BitVec.ofNat 64 (checkOffset second)) :
    ∃ events,
      Native c s events (execute (coordinatePath second) s) ∧
      Engine c (execute (coordinatePath second) s) ∧
      CheckedCoordinate (inputOffset second) (rejectOffset second) s (execute (coordinatePath second) s) :=
  ⟨_, take_coordinate_observed engine second site⟩

end Crypto.P256.PointLoad.RISCV64
