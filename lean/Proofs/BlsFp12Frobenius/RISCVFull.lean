import Proofs.BlsFp12Frobenius.RISCVEqual
import Proofs.BlsFp12Frobenius.RISCVRestore

namespace Crypto.BlsFp12Frobenius.RISCV64.Ambient

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Memory Access BorrowAgreement MemorySchedule)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_pc view_mem restricted_read8 restricted_read64
  restricted_scope restricted_exec restricted_read restricted_write restore_replay)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow within_scope)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Keccak256 (byteLength)

private theorem local_step (scope : BorrowScope) (op : Op) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | ordinary op => exact Crypto.BlsFp6Mul.RISCV64.step_view scope op s
  | unsignedHalfword d r off =>
    simp only [Op.step, view_mem, Crypto.BlsFp6Mul.RISCV64.view_register, Arm64.Memory.read16,
      restricted_read8]
    rfl

private theorem local_accesses (scope : BorrowScope) (op : Op) (s : CPU) :
    op.accesses (view scope s) = op.accesses s :=
  op.accesses_agree (P := fun _ => False) ⟨rfl, rfl, fun _ h => h.elim⟩

private theorem fetch_view (scope : BorrowScope) (bytes : List (Array UInt8)) (base : Addr) (s : CPU) :
    fetch bytes base (view scope s) = fetch bytes base s := by
  unfold fetch
  simp only [view_pc, view_mem]
  congr 1
  funext i
  congr 1
  unfold Crypto.Keccak256.fetchBytes
  apply congrArg List.toArray
  apply List.map_congr_left
  intro o _
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (s.pc + BitVec.ofNat 64 o)) = _
  rw [restricted_read8]; rfl

private theorem permitted_lift (scope : BorrowScope) (m : Memory) (a : Access)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope scope m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem local_access (scope : BorrowScope) (m : Memory) (a : Observation)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  cases a with
  | native a => exact permitted_lift scope m a granted
  | halfwordRead p =>
    have h := Observation.within (Observation.borrowed (restricted_scope scope m) (.halfwordRead p) granted)
    have held : ∀ i < 2, scope.protected (p + BitVec.ofNat 64 i) := h
    simpa only [Observation.permitted, restricted_read held] using granted

private theorem restore_local {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {small output : CPU} {events : List (List Observation)}
    (path : Replay bytes base small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Replay bytes base actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | @step small out op events fetched allowed _ ih =>
    subst small
    rw [local_accesses, view_mem] at allowed
    rw [fetch_view] at fetched
    have broadened : (op.accesses actual).all (Observation.permitted actual.mem) = true :=
      List.all_eq_true.mpr (fun a hit => local_access scope actual.mem a (List.all_eq_true.mp allowed a hit))
    obtain ⟨final, replay, same, untouched⟩ := ih (op.step actual) (local_step scope op actual)
    rw [local_accesses]
    refine ⟨final, .step fetched broadened replay, same, fun p away => (untouched p away).trans ?_⟩
    cases op with
    | ordinary op =>
      apply Crypto.BlsFp6Mul.RISCV64.op_frame scope actual op _ p away
      intro a h
      exact permitted_access_borrow (restricted_scope scope actual.mem) a
        (List.all_eq_true.mp allowed _ (List.mem_map_of_mem h))
    | unsignedHalfword _ _ _ => rfl

private theorem multiply_addr {base : Addr} {start : CPU} (target : start.pc = multiplySite base)
    (j : BlsFp2MulStandard.RISCV64.Image) : j.addr start = (Image.multiply j).base base := by
  cases j <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr, Image.base, target]

private theorem multiply_placed {base : Addr} (c : Invocation base) {start s : CPU}
    (target : start.pc = multiplySite base) (images : Images base s.mem) : BlsFp2MulStandard.RISCV64.Placed start s := by
  constructor <;> intro j <;> rw [multiply_addr target j]
  · exact images.loaded (.multiply j)
  · exact images.execute (.multiply j)
  · exact c.even (.multiply j)

private theorem full_images {base : Addr} (c : Invocation base) {s actual : CPU}
    (mapping : Images base s.mem) (seen : s = view (parameters base c.cpu) actual) :
    Images base actual.mem := by
  subst s
  refine ⟨?_, ?_⟩
  · intro i j fits
    have h := mapping.loaded i j fits
    change UInt8.ofBitVec ((view _ actual).mem.read8 _) = _ at h
    rwa [view_mem, restricted_read8] at h
  · intro i
    have h := mapping.execute i
    rw [view_mem, restricted_exec (code_held c i)] at h
    exact h

theorem schedule_full {base : Addr} (c : Invocation base) {s t actual u : CPU}
    {events : List (List Observation)} (run : Path base s events t)
    (env : MemorySchedule (parameters base c.cpu).protected) (tick : Nat)
    (mapping : Images base s.mem)
    (seen : s = view (parameters base c.cpu) actual)
    (agreement : BorrowAgreement (parameters base c.cpu).protected actual u) :
    ∃ serial out, Path base actual events serial ∧ t = view (parameters base c.cpu) serial ∧
      (∀ p, ¬(parameters base c.cpu).exclusive p → serial.mem.cells p = actual.mem.cells p) ∧
      ScheduledPath base env tick u events out ∧ BorrowAgreement (parameters base c.cpu).protected serial out := by
  induction run generalizing actual u tick with
  | nil => exact ⟨actual, u, .nil _, seen, fun _ _ => rfl, .nil tick u, agreement⟩
  | @localStep s mid out front rest head tail ih =>
    have permission : Crypto.HMACSHA256.RISCV64.ScopedPermissions (parameters base c.cpu) s.mem := by
      rw [seen, view_mem]; exact restricted_scope _ _
    have images := full_images c mapping seen
    obtain ⟨middle, full, viewMid, untouched⟩ := restore_local head actual seen
    obtain ⟨next, first, agrees⟩ := full.scheduled env tick agreement
      (fun e he o ho => Observation.within (head.rights permission e he o ho))
      (fun i hi => code_held c .wrapper i (by change i < byteLength riscvInstructions + 2; omega))
    have headPath : Path base s front mid := by simpa only [List.append_nil] using Path.localStep head (.nil mid)
    have midImage := headPath.keeps_images c.codeBorrow mapping permission
    obtain ⟨serial, final, back, saved, frame, later, same⟩ := ih (tick + front.length) midImage viewMid agrees
    exact ⟨serial, final, .localStep full back, saved, fun p hp => (frame p hp).trans (untouched p hp),
      .wrapper (images.agreement c.codeBorrow agreement) first later, same⟩
  | @negate s mid out front rest head tail ih =>
    have permission : Crypto.HMACSHA256.RISCV64.ScopedPermissions (parameters base c.cpu) s.mem := by
      rw [seen, view_mem]; exact restricted_scope _ _
    have images := full_images c mapping seen
    obtain ⟨middle, full, viewMid, untouched⟩ := restore_replay head actual seen
    obtain ⟨next, first, agrees⟩ := full.scheduled env tick agreement
      (fun e he a ha => within_scope (head.borrowed_accesses permission e he a ha))
      (fun i hi => code_held c .negate i (by change i < byteLength BlsFpNeg.StandardImage.riscvInstructions + 2; omega))
    have headPath : Path base s (nativeEvents front) mid := by simpa only [List.append_nil] using Path.negate head (.nil mid)
    have midImage := headPath.keeps_images c.codeBorrow mapping permission
    obtain ⟨serial, final, back, saved, frame, later, same⟩ := ih (tick + front.length) midImage viewMid agrees
    exact ⟨serial, final, .negate full back, saved, fun p hp => (frame p hp).trans (untouched p hp),
      .negate (images.agreement c.codeBorrow agreement) first later, same⟩
  | @multiply s mid out front rest target head tail ih =>
    have permission : Crypto.HMACSHA256.RISCV64.ScopedPermissions (parameters base c.cpu) s.mem := by
      rw [seen, view_mem]; exact restricted_scope _ _
    have images := full_images c mapping seen
    obtain ⟨middle, full, viewMid, untouched⟩ := restore_multiply (initial := actual) head (by rw [seen]; rfl) actual seen
    have pc : actual.pc = multiplySite base := by rw [seen, view_pc] at target; exact target
    have held : BlsFp2MulStandard.RISCV64.HoldsImage actual (parameters base c.cpu) := by
      constructor
      intro j n fits
      rw [multiply_addr pc j]
      exact code_held c (.multiply j) n fits
    obtain ⟨next, first, agrees⟩ := full.scheduled env tick (multiply_placed c pc images) held agreement
      (head.borrowed_accesses permission)
    have headPath : Path base s (nativeEvents front) mid := by simpa only [List.append_nil] using Path.multiply target head (.nil mid)
    have midImage := headPath.keeps_images c.codeBorrow mapping permission
    obtain ⟨serial, final, back, saved, frame, later, same⟩ := ih (tick + front.length) midImage viewMid agrees
    exact ⟨serial, final, .multiply pc full back, saved, fun p hp => (frame p hp).trans (untouched p hp),
      .multiply pc first later, same⟩

end Crypto.BlsFp12Frobenius.RISCV64.Ambient
