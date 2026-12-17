import Proofs.BlsG2Uncompress.RISCVWalk

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


abbrev PolyRun {P : Addr → Prop} (env : MemorySchedule P) :=
  Crypto.BlsFpSqrt.RISCV64.Standard.BlockSail env

structure CodeImage (scope : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  loaded : Crypto.Poly1305.RISCV64.loaded bytes base s
  placed : ChunkCodePlacement bytes base s.mem
  held : ∀ i < byteLength bytes + 2, scope.protected (base + BitVec.ofNat 64 i)

private theorem CodeImage.scheduled {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {bytes : List (Array UInt8)} {base : Addr} {s live : CPU}
    (image : CodeImage scope bytes base s) (same : BorrowAgreement scope.protected s live) :
    ScheduledCode env bytes base live := by
  refine ⟨?_, ⟨image.placed.window, ?_, image.placed.packed⟩, ?_, ?_⟩
  · intro i hi
    have cell := same.memory _ (image.held i (by omega))
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ cell.symm)).trans (image.loaded i hi)
  · exact (canExec_cells_eq _ _ _ _ (fun i hi => same.memory _ (image.held i hi))).symm.trans image.placed.executable
  · intro i hi
    exact image.held i (by omega)
  · intro tick s allowed
    exact (canExec_cells_eq _ _ _ _ (fun i hi => env.preserves tick s _ (image.held i hi))).symm.trans allowed


private theorem range_in_ram {n : Nat} (positive : 0 < n)
    (held : ∀ i < n, RAMWindow (base + BitVec.ofNat 64 i) 1) : RAMWindow base n := by
  have start := held 0 positive
  simp only [BitVec.add_zero] at start
  have nowrap : base.toNat + n ≤ 2^64 := by
    by_contra bad
    have wrap := held (2^64 - base.toNat) (by omega)
    have zero : base + BitVec.ofNat 64 (2^64 - base.toNat) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := start.1; omega : 2^64 - base.toNat < 2^64),
        Nat.add_sub_of_le (Nat.le_of_lt base.isLt), Nat.mod_self]; rfl
    rw [zero] at wrap
    exact (by have impossible : 0x80000000 ≤ 0 := wrap.1; omega)
  have last := (held (n-1) (by omega)).2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n-1 < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (n-1) < 2^64)] at last
  exact ⟨start.1, by omega⟩

theorem TextImage.schedule (image : TextImage bytes base (view sc s))
    (packed : ∀ c ∈ bytes, ChunkPacked c) (ram : ∀ p, sc.protected p → RAMWindow p 1) :
    CodeImage sc bytes base s := by
  have held (i : Nat) (hi : i < byteLength bytes + 2) : sc.protected (base + BitVec.ofNat 64 i) :=
    (restricted_scope sc s.mem).exec _
      ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp image.executable i hi)
  exact ⟨image.widen.loaded, ⟨range_in_ram (by omega) (fun i h => ram _ (held i h)),
    image.widen.executable, packed⟩, held⟩

private theorem retire_scalar {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {bytes : List (Array UInt8)} {base : Addr} {s t live : CPU} {events : List (List Access)}
    (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (code : CodeImage scope bytes base s) (verified : CheckedSailImage bytes)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat)
    (same : BorrowAgreement scope.protected s live) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ n out, SailRun env tick m live events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected t out := by
  have image : ScheduledCode env bytes base live := code.scheduled same
  obtain ⟨out, scheduled, agree⟩ :=
    run.scheduled env tick same (fun e he a ha => within_scope (rights e he a ha)) image.held
  obtain ⟨n, retired, state, stable⟩ := scheduled.to_sail verified image ram rights board start
  exact ⟨n, out, retired, state, stable, agree⟩

private theorem retire_poly {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {bytes : List (Array UInt8)} {base : Addr} {s t live : CPU} {events : List (List Access)}
    {ops : List Crypto.Poly1305.RISCV64.Op}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t)
    (code : CodeImage scope bytes base s) (verified : PolyCertificate bytes)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat)
    (same : BorrowAgreement scope.protected s live) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ n out, PolyRun env tick m live events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected t out := by
  have image : ScheduledCode env bytes base live := code.scheduled same
  obtain ⟨out, scheduled, agree⟩ :=
    run.scheduled env tick same (fun e he a ha => within_scope (rights e he a ha)) image.held
  have data (e : List Access) (hit : e ∈ events) (a : Access) (member : a ∈ e) (kind : a.isData = true) :=
    data_window_of_scope (rights e hit a member) ram kind
  obtain ⟨n, retired, state, stable⟩ :=
    scheduled.to_sail (scheduled.placement image.image image.place image.held image.executable data)
      verified.valid verified.decode board start
  exact ⟨n, out, retired, state, stable, agree⟩


inductive Scheduled {sc : BorrowScope} (env : MemorySchedule sc.protected) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick m s) : Scheduled env tick m s [] m s
  | scalar {tick m n s t ev} (run : SailRun env tick m s ev n t) : Scheduled env tick m s ev n t
  | poly {tick m n s t ev} (run : PolyRun env tick m s ev n t) : Scheduled env tick m s ev n t
  | power {tick m n s t ev} (run : BlsFpPow.RISCV64.Standard.SailPath env tick m s ev n t) :
      Scheduled env tick m s ev n t
  | inverse {base tick m n s t ev} (run : EnclosingSail env base tick m s ev n t) :
      Scheduled env tick m s ev n t
  | append {tick m n k s t u a b} (head : Scheduled env tick m s a n t)
      (tail : Scheduled env (tick + a.length) n t b k u) : Scheduled env tick m s (a ++ b) k u

theorem Walk.retire (run : Walk s events t) {env : MemorySchedule sc.protected}
    (ram : ∀ p, sc.protected p → RAMWindow p 1) (tick : Nat) {m : Machine} {full live : CPU}
    (small : s = view sc full) (same : BorrowAgreement sc.protected full live)
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ raw n out, t = view sc raw ∧ (∀ p, ¬sc.exclusive p → raw.mem.cells p = full.mem.cells p) ∧
      Scheduled env tick m live events n out ∧ StateAgrees n out ∧ SystemRegistersAgree m n ∧
      BorrowAgreement sc.protected raw out := by
  induction run generalizing tick m full live with
  | nil => exact ⟨full, m, live, small, fun _ _ => rfl, .nil _ _ _, start, fun _ _ => rfl, same⟩
  | scalar image verified path =>
    obtain ⟨raw, replay, seen, frame⟩ := restore_replay path full small
    rw [small] at image path
    have rights := path.borrowed_accesses (restricted_scope sc full.mem)
    obtain ⟨n, out, leg, state, sys, after⟩ := retire_scalar (env := env) replay
      (image.schedule verified.packed ram) verified ram rights tick same board start
    exact ⟨raw, n, out, seen, frame, .scalar leg, state, sys, after⟩
  | poly image verified path =>
    obtain ⟨raw, replay, seen, frame⟩ := restore_poly path full small
    rw [small] at image path
    have rights := path.borrowed_accesses (restricted_scope sc full.mem)
    obtain ⟨n, out, leg, state, sys, after⟩ := retire_poly (env := env) replay
      (image.schedule verified.packed ram) verified.toPolyCertificate ram rights tick same board start
    exact ⟨raw, n, out, seen, frame, .poly leg, state, sys, after⟩
  | power code path =>
    obtain ⟨raw, replay, seen, frame⟩ := restore_power path full small
    rw [small] at code path
    have rights := path.borrowed (restricted_scope sc full.mem)
    have held := code (restricted_scope sc full.mem)
    obtain ⟨out, scheduled, agree⟩ := replay.schedule env held rights tick live same
    obtain ⟨n, leg, state, sys⟩ := scheduled.to_sail ⟨held, ram⟩ rights board start
    exact ⟨raw, n, out, seen, frame, .power leg, state, sys, agree⟩
  | inverse path =>
    cases path with
    | run c p =>
      have rights : ScopedPermissions sc c.cpu.mem := by rw [small]; exact restricted_scope sc full.mem
      obtain ⟨raw, n, out, _, seen, frame, leg, state, sys, after⟩ :=
        restore_enclosing (env := env) (inverse_included c rights) rights p small tick same ram board start
      exact ⟨raw, n, out, seen, frame, .inverse leg, state, sys, after⟩
  | @append s t u a b _ _ first last =>
    obtain ⟨mid, n, next, midView, f, p, state, sys, agree⟩ := first tick small same board start
    obtain ⟨raw, k, out, seen, g, q, final, stable, after⟩ :=
      last (tick + a.length) midView agree (board.of_system sys) state
    exact ⟨raw, k, out, seen, fun p h => (g p h).trans (f p h), .append p q, final, sys.trans stable, after⟩

#print axioms TextImage.schedule
#print axioms Walk.retire

end Crypto.BlsG2Uncompress.RISCV64
