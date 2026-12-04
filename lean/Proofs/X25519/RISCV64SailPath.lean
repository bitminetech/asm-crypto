import Proofs.X25519.RISCV64LinkedDecode
import Proofs.X25519Invert.RISCV64SailLinked

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (Op instruction valid operands_retire)
open Crypto.Keccak256 (DecodedBytes CodeLoaded byteLength)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq allPerm_true_iff)

inductive NativePath (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : NativePath base s [] s
  | step {s out : CPU} {events : List (List Access)} {image : Image} {off : Nat} {op : Op}
      (site : DecodedBytes image.decode Op.width image.bytes 0 off op)
      (pc : s.pc = image.address base + BitVec.ofNat 64 off) (even : s.pc.toNat % 2 = 0)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : NativePath base (op.step s) events out) :
      NativePath base s (op.accesses s :: events) out

structure NativeImages (base : Addr) (s : CPU) : Prop where
  bytes : ∀ r : Image, CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) (r.address base) r.bytes
  placement : ∀ r : Image, ChunkCodePlacement r.bytes (r.address base) s.mem
  readOnly : ∀ (r : Image) (i : Nat), i < byteLength r.bytes →
    let perm := s.mem.perm (r.address base + BitVec.ofNat 64 i)
    (perm.w && !perm.x) = false

theorem NativePath.append {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (first : NativePath base s a t) (rest : NativePath base t b u) :
    NativePath base s (a ++ b) u := by
  induction first with
  | nil => exact rest
  | step site pc align grants _ ih => exact .step site pc align grants (ih rest)

private theorem NativeImages.after {base : Addr} {s : CPU} {op : Op}
    (images : NativeImages base s) (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    NativeImages base (op.step s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r j hj
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (op.protected_cell s _ grants (images.readOnly r j hj)))).trans
      (images.bytes r j hj)
  · intro r
    refine ⟨(images.placement r).window, ?_, (images.placement r).packed⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j hj
    rw [op.permissions]
    exact (allPerm_true_iff _ _ _ _).mp (images.placement r).executable j hj
  · intro r j hj
    simpa only [op.permissions] using images.readOnly r j hj

theorem NativePath.images {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (loaded : NativeImages base s) : NativeImages base out := by
  induction path with
  | nil => exact loaded
  | step _ _ _ grants _ ih => exact ih (loaded.after grants)

theorem NativePath.permissions {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @step s out events image off op site pc even grants tail ih => exact ih.trans (op.permissions s p)

theorem op_readable (op : Op) (s : CPU) (p : Addr) (n : Nat)
    (h : s.mem.canRead p n = true) : (op.step s).mem.canRead p n = true := by
  cases op with
  | shiftRight => exact h
  | core inner =>
    cases inner with
    | core poly => exact (poly.memory_grants s p n).2 h
    | loadUnsignedWord | setIfZero | xorImmediate => exact h
    | branchNonnegative => simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step]; split <;> exact h

theorem NativePath.readable {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : NativePath base s events out) (p : Addr) (n : Nat) (h : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction path with
  | nil => exact h
  | @step s out events image off op site pc even grants tail ih => exact ih (op_readable op s p n h)

theorem NativePath.to_sail {base : Addr} {scope : BorrowScope} (env : MemorySchedule scope.protected)
    {start serial : CPU} {events : List (List Access)}
    (path : NativePath base start events serial)
    (images : NativeImages base start)
    (scopeCode : ∀ (r : Image) (j : Nat), j < byteLength r.bytes + 2 →
      scope.protected (r.address base + BitVec.ofNat 64 j))
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (authorized : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (tick : Nat) {scheduled : CPU} {m : Machine} (agreement : BorrowAgreement scope.protected start scheduled)
    (board : ScalarBoard m) (view : StateAgrees m scheduled) :
    ∃ final out, OpSchedule instruction Op.width Op.step Op.accesses env tick m scheduled events final out ∧
      BorrowAgreement scope.protected serial out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing tick scheduled m with
  | nil => exact ⟨m, scheduled, .nil .., agreement, view, fun _ _ => rfl⟩
  | @step start serial events image off op site pc even grants tail stepRest =>
    let advanced := scheduled.write (env.advance tick scheduled)
    let resumed := resumeRAM m advanced.mem
    have before : BorrowAgreement scope.protected start advanced :=
      agreement.trans ⟨rfl, rfl, env.preserves tick scheduled⟩
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed advanced := resumeRAM_registers m scheduled _ view.regs
    have within (a : Access) (hit : a ∈ op.accesses start) :=
      within_scope (authorized _ List.mem_cons_self a hit)
    have seen := op.accesses_agree before
    have cells (r : Image) (j : Nat) (hj : j < byteLength r.bytes + 2) :=
      before.memory _ (scopeCode r j hj)
    have code : CodeLoaded (fun p => UInt8.ofBitVec (advanced.mem.read8 p)) (image.address base) image.bytes := by
      intro j hj
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells image j (by omega)).symm)).trans
        (images.bytes image j hj)
    have place : ChunkCodePlacement image.bytes (image.address base) advanced.mem :=
      ⟨(images.placement image).window,
        (canExec_cells_eq _ _ _ _ (cells image)).symm.trans (images.placement image).executable,
        (images.placement image).packed⟩
    have position : advanced.pc = image.address base + BitVec.ofNat 64 off := before.pc.symm.trans pc
    have aligned : advanced.pc.toNat % 2 = 0 := before.pc ▸ even
    have native : OperandMemory advanced (op.accesses advanced) := by
      refine ⟨?_, ?_⟩
      · rw [← seen]
        apply List.all_eq_true.mpr
        intro a hit
        rw [← a.permitted_agrees start.mem advanced.mem _ before.memory (within a hit)]
        exact List.all_eq_true.mp grants a hit
      · intro a hit kind
        rw [← seen] at hit
        have holds := within a hit
        cases a with
        | fetch => cases kind
        | read | write => exact RAMWindow.of_bytes (fun j hj => ram _ (holds j hj))
    obtain ⟨packed, fetchPlace⟩ := place.site_fetch site position aligned
    have cert := image.sail_decode resumed site.before.length rb.decode (DecodedBytes.live_chunk site code).1
    obtain ⟨ast, dec, proj⟩ := certified_packed_chunk_fetched site code position packed cert
    have legal : valid op = true := by
      have member : site.bytes ∈ image.bytes :=
        (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
      simpa only [site.decoded, Option.any_some] using List.all_eq_true.mp image.operands_checked _ member
    obtain ⟨next, retired, nextView, stable⟩ := operands_retire rb rv aligned legal native proj
    have actual := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have remaining := fun e hit => authorized e (List.mem_cons_of_mem _ hit)
    obtain ⟨final, out, replay, result, agree, regs⟩ :=
      stepRest (images.after grants) remaining (tick + 1) (op.step_agrees before within) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    refine ⟨final, out, ?_, result, agree, resumedRegisters.trans (stable.trans regs)⟩
    rw [seen]
    exact .cons dec proj actual replay

end Crypto.X25519.Ladder.RISCV64
