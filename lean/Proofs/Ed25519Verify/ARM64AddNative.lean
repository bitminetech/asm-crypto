import Proofs.Ed25519Verify.ARM64ChildCursor
import Proofs.Ed25519PointAdd.ARM64Paired
import Proofs.Ed25519Sign.ARM64PointEncodeNative

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.Sign.ARM64 (Schedule liftCallAccess)
open Crypto.Ed25519.PointAdd.ARM64 (Invocation SamePublic SerialResult image borrow serial_addition input rightInput output
  inputRegion rightRegion outputRegion pointAt viewPoint viewInputRegion viewRightRegion viewOutputRegion)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_scoped restore_linked_path)
open private fetch_det from Proofs.Ed25519Sign.ARM64PointEncodeNative

theorem linked_unique {I : Type} {images : I → Program} {s out other : State}
    {left right : List InstructionObservation} {scope : BorrowScope} {stop : BitVec 64}
    (a : LinkedExecution images s left out) (b : LinkedExecution images s right other)
    (ownA : ∀ ev ∈ left, CallAccess scope (observedAccessEvent ev))
    (ownB : ∀ ev ∈ right, CallAccess scope (observedAccessEvent ev))
    (one : out.pc = stop) (two : other.pc = stop)
    (outside : ¬scope.protected stop) : left = right ∧ out = other := by
  induction a generalizing right other with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | step _ _ _ _ _ =>
      exact (outside (one ▸ (ownB _ List.mem_cons_self).1 _ (.inl ⟨0, by decide, by simp [instructionObservation]⟩))).elim
  | step _ _ _ f _ ih =>
    cases b with
    | nil =>
      exact (outside (two ▸ (ownA _ List.mem_cons_self).1 _ (.inl ⟨0, by decide, by simp [instructionObservation]⟩))).elim
    | step _ _ _ g _ =>
      cases fetch_det f g
      obtain ⟨rfl, rfl⟩ := ih (by assumption) (fun ev ok => ownA ev (List.mem_cons_of_mem _ ok))
        (fun ev ok => ownB ev (List.mem_cons_of_mem _ ok)) one two
      exact ⟨rfl, rfl⟩

private theorem pairedReturns {base : BitVec 64} {c d : Invocation base} (agree : SamePublic c d) :
    ∃ s t ev, LinkedExecution (Crypto.Ed25519.PointAdd.ARM64.image base) c.cpu ev s ∧ LinkedExecution (Crypto.Ed25519.PointAdd.ARM64.image base) d.cpu ev t ∧
      s.pc = c.cpu.readReg64 .lr ∧ t.pc = d.cpu.readReg64 .lr := by
  open Crypto.Ed25519.PointAdd.ARM64 in
  open Crypto.Poly1305.ARM64 (addImm) in
  obtain ⟨s, t, ev, one, two, ea, eb, za, zb⟩ := pairedPrefix agree 18 (by decide)
  open Crypto.Ed25519.PointAdd.ARM64 in
  obtain ⟨a, sa, _, fa⟩ := returnReplay ea
  open Crypto.Ed25519.PointAdd.ARM64 in
  obtain ⟨b, sb, _, fb⟩ := returnReplay eb
  have pc := ea.pc.trans eb.pc.symm
  have sp : s.sp = t.sp := ea.stack.trans ((congrArg (· - 672#64) agree.stack).trans eb.stack.symm)
  have h : a = b := by
    open Crypto.Ed25519.PointAdd.ARM64 in
    open Crypto.Poly1305.ARM64 (addImm) in
    rw [fa, fb, returnPublicShape ea (za (by decide)), returnPublicShape eb (zb (by decide)), addImm,
      sp_immediate_observation_eq .ADD 576#12 false _ _ pc sp, pc, sp, agree.link]
  rw [← h] at sb
  exact ⟨_, _, _, one.append sa, two.append sb,
    (Crypto.Ed25519.PointAdd.ARM64.returnRegisters ea (za (by decide))).1,
    (Crypto.Ed25519.PointAdd.ARM64.returnRegisters eb (zb (by decide))).1⟩

structure AddOwnership (base : BitVec 64) (scope : BorrowScope) (s : State) : Prop where
  read : ∀ p, (borrow base s).protected p → scope.protected p
  write : ∀ p, (borrow base s).exclusive p → scope.exclusive p

structure Added {base : BitVec 64} (c : Invocation base) (out : State) : Prop where
  sum : (fields (output c.cpu out)).point =
    Crypto.Ed25519.PublicKey.add (fields (input c.cpu)).point (fields (rightInput c.cpu)).point
  formed : WellFormed (output c.cpu out)
  abi : ModeledCPUABI c.cpu out
  pc : out.pc = c.cpu.readReg64 .lr
  live : out.status = .Running

set_option maxRecDepth 14000 in
private theorem promoteAdd {base scope} (c : Invocation base)
    (ownership : AddOwnership base scope c.cpu) {ev final}
    (run : LinkedExecution (Crypto.Ed25519.PointAdd.ARM64.image base) c.clipped.cpu ev final) (value : SerialResult c.clipped final)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨c.cpu, fpcr⟩ ev ⟨out, fpcr⟩) ∧ Added c out ∧
      (∀ p, scope.protected p → ¬(borrow base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p) := by
  have rights := run.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  have access (e : InstructionObservation) (hit : e ∈ ev) := liftCallAccess ownership.read ownership.write (rights e hit)
  obtain ⟨serial, path, endpoint, outside⟩ := restore_linked_path run c.cpu rfl
  obtain ⟨out, scheduled, cpu, cells⟩ := path.scheduled_owned env access tick c.cpu rfl (fun _ _ => rfl)
  have projected : CPUProjection final = CPUProjection out := by
    rw [endpoint, Crypto.Ed25519.PointAdd.ARM64.proportion, cpu]
  have fixed (r : Reg) : out.readReg64 r = final.readReg64 r :=
    (projection_read64 out r).symm.trans ((congrArg (fun s : State => s.readReg64 r) projected).symm.trans
      (projection_read64 final r))
  have actualPoint : output c.clipped.cpu final = output c.cpu out := by
    unfold output
    rw [show outputRegion c.clipped.cpu = outputRegion c.cpu from rfl, endpoint, viewPoint]
    apply Vector.ext
    intro i fit
    simp only [pointAt, Vector.getElem_ofFn]
    have hit := caller_region_contains_offset (outputRegion c.cpu) c.outputFits i fit
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (cells _ (.inr (ownership.write _ (.inr hit)))))
  have leftPoint : input c.clipped.cpu = input c.cpu := by
    unfold input
    rw [show inputRegion c.clipped.cpu = inputRegion c.cpu from rfl]
    exact viewPoint _ _ _
  have rightPoint : rightInput c.clipped.cpu = rightInput c.cpu := by
    unfold rightInput
    rw [show rightRegion c.clipped.cpu = rightRegion c.cpu from rfl]
    exact viewPoint _ _ _
  have abi : ModeledCPUABI c.cpu out := by
    refine ⟨?_, (congrArg State.sp projected).symm.trans value.stack,
      (congrArg State.vregs projected).symm.trans value.abi.vectors,
      (congrArg State.fpsr projected).symm.trans value.abi.fpsr,
      (congrArg State.tpidrEl0 projected).symm.trans value.abi.threadPointer⟩
    funext i
    exact (fixed _).trans ((congrFun value.abi.nonvolatile i).trans (view_reg _ _ _))
  exact ⟨out, fun fpcr => Schedule.ofLocal scheduled access fpcr,
    ⟨by simpa only [actualPoint, leftPoint, rightPoint] using value.coordinates, actualPoint ▸ value.valid, abi,
      (congrArg State.pc projected).symm.trans (value.link.trans (view_reg _ _ _)),
      (congrArg State.status projected).symm.trans value.running⟩,
    fun p held h => (cells p held).symm.trans (outside p h)⟩

set_option maxRecDepth 15000 in
theorem add_scheduled_pair {base scopeL scopeR} {l r : Invocation base} (agree : SamePublic l r)
    (oL : AddOwnership base scopeL l.cpu) (oR : AddOwnership base scopeR r.cpu)
    (stopL : ¬(borrow base l.cpu).protected (l.cpu.readReg64 .lr))
    (stopR : ¬(borrow base r.cpu).protected (r.cpu.readReg64 .lr))
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tickL tickR : Nat) :
    ∃ a b ev, (∀ fpcr, Schedule envL tickL ⟨l.cpu, fpcr⟩ ev ⟨a, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tickR ⟨r.cpu, fpcr⟩ ev ⟨b, fpcr⟩) ∧
      Added l a ∧ Added r b ∧
      (∀ p, scopeL.protected p → ¬(borrow base l.cpu).exclusive p → a.mem.cells p = l.cpu.mem.cells p) ∧
      (∀ p, scopeR.protected p → ¬(borrow base r.cpu).exclusive p → b.mem.cells p = r.cpu.mem.cells p) ∧
      ev.length ≤ 1695 := by
  have viewAgree : SamePublic l.clipped r.clipped := by
    obtain ⟨sp, li, ri, dst, lr⟩ := agree
    refine ⟨sp, ?_, ?_, ?_, lr⟩
    · simpa only [viewInputRegion] using li
    · simpa only [viewRightRegion] using ri
    · simpa only [viewOutputRegion] using dst
  obtain ⟨_, _, events, lp, rp, lpc, rpc⟩ := pairedReturns viewAgree
  obtain ⟨_, ev, left, count, la⟩ := serial_addition l.clipped
  obtain ⟨_, ef, right, _, rb⟩ := serial_addition r.clipped
  have lscope := view_scoped (borrow base l.cpu) l.cpu.mem
  have rscope := view_scoped (borrow base r.cpu) r.cpu.mem
  have zL : ev = events :=
    (linked_unique left lp (left.borrowed_accesses lscope) (lp.borrowed_accesses lscope) la.link lpc stopL).1
  have zR : ef = events :=
    (linked_unique right rp (right.borrowed_accesses rscope) (rp.borrowed_accesses rscope) rb.link rpc stopR).1
  obtain ⟨a, ap, av, af⟩ := promoteAdd l oL left la envL tickL
  obtain ⟨b, bp, bv, bf⟩ := promoteAdd r oR right rb envR tickR
  exact ⟨a, b, events, zL ▸ ap, zR ▸ bp, av, bv, af, bf, zL ▸ count⟩

end Crypto.Ed25519.Verify.ARM64
