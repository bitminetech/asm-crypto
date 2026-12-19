import Proofs.P256PointAdd.RISCVLinked
import Proofs.P256PointLoad.RISCVNative

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (loaded CodeGrants DataGrants callerEnter callerLeave)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded Replay SailRun)
open Crypto.P256.PointLoad.RISCV64 (SailPath)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 19000
set_option maxHeartbeats 10000000

structure ImageSites (base : Addr) (scope : BorrowScope) (s : CPU) : Prop where
  loaded : ∀ r : Routine, Loaded r.bytes (r.address base) s.mem
  placed : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) s.mem
  held : ∀ r : Routine, ∀ j < byteLength r.bytes + 2,
    scope.protected (r.address base + BitVec.ofNat 64 j)

private theorem keep_replay {base : Addr} {scope : BorrowScope} {bytes : List (Array UInt8)}
    {atBase : Addr} {s t : CPU} {events} (path : Replay bytes atBase s events t)
    (sites : ImageSites base scope s) (permitted : ScopedPermissions scope s.mem) :
    ImageSites base scope t ∧ ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact ⟨sites, permitted⟩
  | @step s t op events fetched grants tail ih =>
    have perm (p : Addr) := op.permissions s p
    refine ih ⟨?_, ?_, sites.held⟩ (permitted.preserved perm)
    · intro r j bounded
      have executable := (allPerm_true_iff _ (·.x) _ _).mp (sites.placed r).executable j (by omega)
      have protectedByte := op.protected_cell s (r.address base + BitVec.ofNat 64 j) grants
        (by simp only [executable, Bool.not_true, Bool.and_false])
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ protectedByte)).trans (sites.loaded r j bounded)
    · intro r
      have old := sites.placed r
      have same := allPerm_eq_of_perm perm (·.x) (r.address base) (byteLength r.bytes + 2)
      exact ⟨old.window, by simpa only [Arm64.Memory.canExec, same] using old.executable, old.packed⟩

theorem Native.preserves_sites {base : Addr} {s t : CPU} {events} (path : Native base s events t)
    {scope : BorrowScope} (sites : ImageSites base scope s) (permitted : ScopedPermissions scope s.mem) :
    ImageSites base scope t ∧ ScopedPermissions scope t.mem := by
  induction path with
  | nil => exact ⟨sites, permitted⟩
  | segment run => exact keep_replay run sites permitted
  | append _ _ before after =>
    obtain ⟨middleSites, middlePermitted⟩ := before sites permitted
    exact after middleSites middlePermitted

private theorem realize_segment {base : Addr} {r : Routine} {s t current : CPU} {events}
    {scope : BorrowScope} {env : MemorySchedule scope.protected} {tick}
    (path : Replay r.bytes (r.address base) s events t)
    (sites : ImageSites base scope s) (rights : ScopedPermissions scope s.mem)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (agree : BorrowAgreement scope.protected s current)
    {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine current) :
    ∃ final out, SailRun env tick machine current events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement scope.protected t out := by
  have held := sites.held r
  have borrowed := path.borrowed_accesses rights
  obtain ⟨out, scheduled, related⟩ := path.scheduled env tick agree
    (fun event member a seen => within_scope (borrowed event member a seen))
    (fun j h => held j (by omega))
  have checked := r.verified
  have code : ScheduledCode env r.bytes (r.address base) current := by
    refine ⟨?_, ⟨(sites.placed r).window, ?_, checked.packed⟩, fun j fits => held j (by omega), ?_⟩
    · intro j fits
      have same := agree.memory _ (held j (by omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (sites.loaded r j fits)
    · have same (j : Nat) (fits : j < byteLength r.bytes + 2) := agree.memory _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans (sites.placed r).executable
    · intro pos cpu exec
      have same (j : Nat) (fits : j < byteLength r.bytes + 2) := env.preserves pos cpu _ (held j fits)
      exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
  obtain ⟨final, retired, matchesOut, stable⟩ := scheduled.to_sail checked code ram borrowed board view
  exact ⟨final, out, retired, matchesOut, stable, related⟩

/-- The linked parent and relocated children each positively retire in Sail.
    Scheduled interleavings preserve the caller-owned final view. -/
theorem Native.scheduled {base : Addr} {s t : CPU} {events} (path : Native base s events t)
    {scope : BorrowScope} (sites : ImageSites base scope s) (permissions : ScopedPermissions scope s.mem)
    (env : MemorySchedule scope.protected) (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} {current : CPU}
    (board : ScalarBoard machine) (view : StateAgrees machine current)
    (agree : BorrowAgreement scope.protected s current) :
    ∃ final out, SailPath env tick machine current events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement scope.protected t out := by
  induction path generalizing tick machine current with
  | nil => exact ⟨machine, current, .nil _ _ _, view, fun _ _ => rfl, agree⟩
  | segment run =>
    obtain ⟨final, out, retired, agrees, sys, borrow⟩ :=
      realize_segment run sites permissions ram agree board view
    exact ⟨final, out, .segment retired, agrees, sys, borrow⟩
  | @append s mid t first last left right ihLeft ihRight =>
    obtain ⟨midSites, midPermissions⟩ := left.preserves_sites sites permissions
    obtain ⟨m, now, retiredFirst, viewFirst, sysFirst, borrowFirst⟩ :=
      ihLeft sites permissions tick board view agree
    obtain ⟨final, out, retiredLast, viewLast, sysLast, borrowLast⟩ :=
      ihRight midSites midPermissions (tick + first.length) (board.of_system sysFirst) viewFirst borrowFirst
    exact ⟨final, out, .append retiredFirst retiredLast, viewLast, sysFirst.trans sysLast, borrowLast⟩

theorem execute_sail_with_frame_grants {base : Addr} (s : CPU) (firstPoint secondPoint : Point Montgomery)
    {scope : BorrowScope} (sites : ImageSites base scope s)
    (permissions : ScopedPermissions scope s.mem)
    (env : MemorySchedule scope.protected) (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (tick : Nat) {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine s)
    (start : s.pc = base) (code : loaded image base s) (exec : CodeGrants image base s)
    (save : DataGrants (enterCode ++ setup) s)
    (copyInGrant : DataGrants inputCopies (openFrame s))
    (inputGeometry : InputGeometry s)
    (work : Resources base (loadPoint s))
    (firstX : values (loadPoint s) 0 = firstPoint.x.raw.val)
    (firstY : values (loadPoint s) 1 = firstPoint.y.raw.val)
    (firstZ : values (loadPoint s) 2 = firstPoint.z.raw.val)
    (secondX : values (loadPoint s) 3 = secondPoint.x.raw.val)
    (secondY : values (loadPoint s) 4 = secondPoint.y.raw.val)
    (secondZ : values (loadPoint s) 5 = secondPoint.z.raw.val)
    (b : values (loadPoint s) 14 = coefficient.raw.val)
    (output : ∀ t, CallSequence base (List.finRange 43) (loadPoint s) t →
      DataGrants outputCopies t ∧ DataGrants leaveCode (storePoint t) ∧
      (source copyOut t).Valid ∧ (destination copyOut t).Valid ∧
      (destination copyOut t).Disjoint (source copyOut t))
    (outputValid : (Region.mk (s.reg 12#5) 96).Valid)
    (outputHeld : ∀ addr, (Region.mk (s.reg 12#5) 96).Contains addr → scope.protected addr) :
    ∃ ideal out final events, SailPath env tick machine s events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected ideal out ∧
      out.reg 2#5 = s.reg 2#5 ∧
      pointAt out (s.reg 12#5) =
        ⟨(reference firstPoint secondPoint).x.raw.val, (reference firstPoint secondPoint).y.raw.val, (reference firstPoint secondPoint).z.raw.val⟩ := by
  obtain ⟨ideal, events, native, stack, value⟩ :=
    execute_linked_with_frame_grants s firstPoint secondPoint start code exec save copyInGrant inputGeometry work firstX firstY firstZ secondX secondY secondZ b output
  obtain ⟨final, out, retired, agrees, system, related⟩ :=
    native.scheduled sites permissions env ram tick board view (BorrowAgreement.refl _ _)
  have restored : out.reg 2#5 = s.reg 2#5 := by
    have reg : out.reg 2#5 = ideal.reg 2#5 := by
      unfold Crypto.RISCV64.CPU.reg
      rw [related.registers]
    exact reg.trans stack
  have limbs (offset : Nat) (fit : offset + 32 ≤ 96) :=
    Crypto.P256.PointLoad.read_limbs_on outputValid
      (fun addr contains => (related.memory addr (outputHeld addr contains)).symm) offset fit
  have result : pointAt out (s.reg 12#5) = pointAt ideal (s.reg 12#5) := by
    unfold pointAt
    have x : readLimbs out.mem (s.reg 12#5) = readLimbs ideal.mem (s.reg 12#5) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using limbs 0 (by decide)
    have y : readLimbs out.mem (s.reg 12#5 + 32#64) = readLimbs ideal.mem (s.reg 12#5 + 32#64) :=
      limbs 32 (by decide)
    have z : readLimbs out.mem (s.reg 12#5 + 64#64) = readLimbs ideal.mem (s.reg 12#5 + 64#64) :=
      limbs 64 (by decide)
    rw [x, y, z]
  exact ⟨ideal, out, final, events, retired, agrees, system, related, restored, result.trans value⟩

end Crypto.P256.PointAdd.RISCV64
