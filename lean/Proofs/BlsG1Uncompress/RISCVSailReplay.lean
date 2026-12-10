import Proofs.BlsG1Uncompress.RISCVReplayView
import Proofs.BlsFpSqrt.RISCVStandardLinkedSail
import Proofs.ModularAdd.RISCVSail

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

abbrev PolyRun {P : Addr → Prop} (env : MemorySchedule P) :=
  Crypto.BlsFpSqrt.RISCV64.Standard.BlockSail env

abbrev SqrtRun {P : Addr → Prop} (env : MemorySchedule P) :=
  Crypto.BlsFpSqrt.RISCV64.Standard.SailPath env

/-- The checked Sail retirements of the scheduled caller state. -/
inductive SailReplay {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailReplay env tick m s [] m s
  | scalar {tick : Nat} {m n k : Machine} {s t u : CPU} {front back : List (List Access)}
      (leg : SailRun env tick m s front n t)
      (rest : SailReplay env (tick + front.length) n t back k u) :
      SailReplay env tick m s (front ++ back) k u
  | poly {tick : Nat} {m n k : Machine} {s t u : CPU} {front back : List (List Access)}
      (leg : PolyRun env tick m s front n t)
      (rest : SailReplay env (tick + front.length) n t back k u) :
      SailReplay env tick m s (front ++ back) k u
  | sqrt {tick : Nat} {m n k : Machine} {s t u : CPU} {front back : List (List Access)}
      (leg : SqrtRun env tick m s front n t)
      (rest : SailReplay env (tick + front.length) n t back k u) :
      SailReplay env tick m s (front ++ back) k u

theorem SailReplay.append {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {a b : List (List Access)}
    (head : SailReplay env tick m s a n t)
    (tail : SailReplay env (tick + a.length) n t b k u) :
    SailReplay env tick m s (a ++ b) k u := by
  induction head with
  | nil => exact tail
  | scalar leg rest ih =>
    rw [List.append_assoc]
    exact .scalar leg (ih (by simpa only [List.length_append, Nat.add_assoc] using tail))
  | poly leg rest ih =>
    rw [List.append_assoc]
    exact .poly leg (ih (by simpa only [List.length_append, Nat.add_assoc] using tail))
  | sqrt leg rest ih =>
    rw [List.append_assoc]
    exact .sqrt leg (ih (by simpa only [List.length_append, Nat.add_assoc] using tail))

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

private theorem CodeImage.after {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    (code : CodeImage scope bytes base s) (loaded : Crypto.Poly1305.RISCV64.loaded bytes base t)
    (exec : t.mem.canExec base (byteLength bytes + 2) = true) : CodeImage scope bytes base t :=
  ⟨loaded, ⟨code.placed.window, exec, code.placed.packed⟩, code.held⟩

structure PolyCertificate (bytes : List (Array UInt8)) : Prop where
  valid : (bytes.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true
  decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk bytes m n

structure Images (scope : BorrowScope) (base : Addr)
    (polyChildren scalarChildren : List (List (Array UInt8) × Addr)) (s : CPU) : Prop where
  wrapper : CodeImage scope riscvInstructions base s
  poly : ∀ bytes addr, (bytes, addr) ∈ polyChildren → CodeImage scope bytes addr s
  scalar : ∀ bytes addr, (bytes, addr) ∈ scalarChildren → CodeImage scope bytes addr s

structure SailPlacement (scope : BorrowScope) (base : Addr)
    (polyChildren scalarChildren : List (List (Array UInt8) × Addr)) : Prop where
  poly : ∀ bytes addr, (bytes, addr) ∈ polyChildren → PolyCertificate bytes
  scalar : ∀ bytes addr, (bytes, addr) ∈ scalarChildren → CheckedSailImage bytes
  sqrt : Crypto.BlsFpSqrt.RISCV64.Standard.Placement (sqrtStandardTarget base) scope
  ram : ∀ p, scope.protected p → RAMWindow p 1

theorem Images.after_linked {scope : BorrowScope} {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (images : Images scope base polyChildren scalarChildren s)
    (run : LinkedReplay base polyChildren s events t) : Images scope base polyChildren scalarChildren t := by
  have keep {bytes : List (Array UInt8)} {addr : Addr} (image : CodeImage scope bytes addr s) :=
    run.keeps_executable_image image.loaded image.placed.executable
  exact ⟨images.wrapper.after (keep images.wrapper).1 (keep images.wrapper).2,
    fun bytes addr hit => (images.poly bytes addr hit).after (keep (images.poly bytes addr hit)).1 (keep (images.poly bytes addr hit)).2,
    fun bytes addr hit => (images.scalar bytes addr hit).after (keep (images.scalar bytes addr hit)).1 (keep (images.scalar bytes addr hit)).2⟩

theorem Images.after_extended {scope : BorrowScope} {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (images : Images scope base polyChildren scalarChildren s)
    (run : ExtendedReplay base polyChildren scalarChildren s events t) : Images scope base polyChildren scalarChildren t := by
  have keep {bytes : List (Array UInt8)} {addr : Addr} (image : CodeImage scope bytes addr s) :=
    run.keeps_executable_image image.loaded image.placed.executable
  exact ⟨images.wrapper.after (keep images.wrapper).1 (keep images.wrapper).2,
    fun bytes addr hit => (images.poly bytes addr hit).after (keep (images.poly bytes addr hit)).1 (keep (images.poly bytes addr hit)).2,
    fun bytes addr hit => (images.scalar bytes addr hit).after (keep (images.scalar bytes addr hit)).1 (keep (images.scalar bytes addr hit)).2⟩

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

private theorem LinkedReplay.retire {scope : BorrowScope} {env : MemorySchedule scope.protected} {base : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t live : CPU} {events : List (List Access)} (run : LinkedReplay base polyChildren s events t)
    (images : Images scope base polyChildren scalarChildren s)
    (place : SailPlacement scope base polyChildren scalarChildren)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat)
    (same : BorrowAgreement scope.protected s live) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ n out, SailReplay env tick m live events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected t out := by
  induction run generalizing tick live m with
  | nil => exact ⟨m, live, .nil _ _ _, start, fun _ _ => rfl, same⟩
  | @wrapper s t op events fetched granted rest ih =>
    have one : Replay base s [op.accesses s] (op.step s) := .step fetched granted (.nil _)
    have firstRights (e : List Access) (he : e ∈ [op.accesses s]) :=
      rights e (List.mem_cons.mpr (.inl (List.mem_singleton.mp he)))
    obtain ⟨mid, next, head, view, stable, nextSame⟩ :=
      retire_scalar (env := env) one.shared images.wrapper wrapper_sail place.ram firstRights tick same board start
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_linked one.linked) (fun e he => rights e (List.mem_cons_of_mem _ he))
        (tick + 1) nextSame (board.of_system stable) view
    exact ⟨n, out, .scalar head tail, final, stable.trans system, result⟩
  | @child s t op events bytes addr member fetched granted rest ih =>
    have one : Crypto.Poly1305.RISCV64.Replay bytes addr s [op] [op.accesses s] (op.step s) :=
      .step fetched granted (.nil _)
    have firstRights (e : List Access) (he : e ∈ [op.accesses s]) :=
      rights e (List.mem_cons.mpr (.inl (List.mem_singleton.mp he)))
    obtain ⟨mid, next, head, view, stable, nextSame⟩ :=
      retire_poly (env := env) one (images.poly bytes addr member) (place.poly bytes addr member)
        place.ram firstRights tick same board start
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_linked (child_linked member one)) (fun e he => rights e (List.mem_cons_of_mem _ he))
        (tick + 1) nextSame (board.of_system stable) view
    exact ⟨n, out, .poly head tail, final, stable.trans system, result⟩

private theorem StandardMixedReplay.retire {scope : BorrowScope} {env : MemorySchedule scope.protected} {base : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t live : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (images : Images scope base polyChildren scalarChildren s)
    (place : SailPlacement scope base polyChildren scalarChildren)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat)
    (same : BorrowAgreement scope.protected s live) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ n out, SailReplay env tick m live events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected t out := by
  induction run generalizing tick live m with
  | nil => exact ⟨m, live, .nil _ _ _, start, fun _ _ => rfl, same⟩
  | @poly s middle t a b front rest ih =>
    obtain ⟨mid, next, head, view, stable, nextSame⟩ := front.retire (env := env) images place
      (fun e he => rights e (List.mem_append_left _ he)) tick same board start
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_linked front) (fun e he => rights e (List.mem_append_right _ he))
        (tick + a.length) nextSame (board.of_system stable) view
    exact ⟨n, out, head.append tail, final, stable.trans system, result⟩
  | @scalar s middle t a b bytes addr member front rest ih =>
    obtain ⟨mid, next, head, view, stable, nextSame⟩ := retire_scalar (env := env) front
      (images.scalar bytes addr member) (place.scalar bytes addr member) place.ram
      (fun e he => rights e (List.mem_append_left _ he)) tick same board start
    have only : ExtendedReplay base polyChildren scalarChildren s a middle := by
      simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.scalar member front (.nil middle)) (.nil middle)
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_extended only) (fun e he => rights e (List.mem_append_right _ he))
        (tick + a.length) nextSame (board.of_system stable) view
    exact ⟨n, out, .scalar head tail, final, stable.trans system, result⟩

theorem ExtendedReplay.retire {scope : BorrowScope} {env : MemorySchedule scope.protected} {base : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t live : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (images : Images scope base polyChildren scalarChildren s)
    (place : SailPlacement scope base polyChildren scalarChildren)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) (tick : Nat)
    (same : BorrowAgreement scope.protected s live) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m live) :
    ∃ n out, SailReplay env tick m live events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected t out := by
  induction run generalizing tick live m with
  | nil => exact ⟨m, live, .nil _ _ _, start, fun _ _ => rfl, same⟩
  | @mixed s middle t a b front rest ih =>
    obtain ⟨mid, next, head, view, stable, nextSame⟩ := front.retire (env := env) images place
      (fun e he => rights e (List.mem_append_left _ he)) tick same board start
    have only : ExtendedReplay base polyChildren scalarChildren s a middle := by
      simpa only [List.append_nil] using ExtendedReplay.mixed front (.nil middle)
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_extended only) (fun e he => rights e (List.mem_append_right _ he))
        (tick + a.length) nextSame (board.of_system stable) view
    exact ⟨n, out, head.append tail, final, stable.trans system, result⟩
  | @sqrt s middle t a b front rest ih =>
    have own (e : List Access) (he : e ∈ a) := rights e (List.mem_append_left b he)
    obtain ⟨next, scheduled, nextSame⟩ := front.schedule env place.sqrt own tick live same
    obtain ⟨mid, head, view, stable⟩ := scheduled.to_sail place.sqrt own board start
    have only : ExtendedReplay base polyChildren scalarChildren s a middle := by
      simpa only [List.append_nil] using ExtendedReplay.sqrt front (.nil middle)
    obtain ⟨n, out, tail, final, system, result⟩ :=
      ih (images.after_extended only) (fun e he => rights e (List.mem_append_right _ he))
        (tick + a.length) nextSame (board.of_system stable) view
    exact ⟨n, out, .sqrt head tail, final, stable.trans system, result⟩

/-- Lift the exact proof-view observations and retire them on the ambient caller
    under the supplied memory schedule, keeping a full-state serial witness. -/
theorem ExtendedReplay.retire_view {scope : BorrowScope} {env : MemorySchedule scope.protected} {base : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s proofOut : CPU} {events : List (List Access)}
    (run : ExtendedReplay base polyChildren scalarChildren (Crypto.BlsFp6Mul.RISCV64.view scope s) events proofOut)
    (images : Images scope base polyChildren scalarChildren s)
    (place : SailPlacement scope base polyChildren scalarChildren) (tick : Nat) {m : Machine}
    (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ n out serial, SailReplay env tick m s events n out ∧ StateAgrees n out ∧
      SystemRegistersAgree m n ∧ BorrowAgreement scope.protected serial out ∧
      proofOut = Crypto.BlsFp6Mul.RISCV64.view scope serial ∧
      ExtendedReplay base polyChildren scalarChildren s events serial ∧
      (∀ p, ¬scope.exclusive p → serial.mem.cells p = s.mem.cells p) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) := by
  have own := run.borrowed (Crypto.BlsFp6Mul.RISCV64.restricted_scope scope s.mem)
  obtain ⟨serial, path, view, frame⟩ := run.restore scope s rfl
  obtain ⟨n, out, scheduled, final, stable, agree⟩ :=
    path.retire (env := env) images place own tick (BorrowAgreement.refl _ _) board start
  exact ⟨n, out, serial, scheduled, final, stable, agree, view, path, frame, own⟩

end Crypto.BlsG1Uncompress.RISCV64
