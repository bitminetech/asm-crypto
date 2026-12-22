import Proofs.P256PointAdd.RISCVInvocationTrace

namespace Crypto.P256.PointAdd.RISCV64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.RISCV64 (SailPath)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 20000
set_option maxHeartbeats 11000000

def codeRegion (base : Addr) (r : Routine) : Region := ⟨r.address base, byteLength r.bytes + 2⟩

def borrowScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (inputBuffer s).Contains p ∨ (secondBuffer s).Contains p ∨ (tableAt base).Contains p ∨ ∃ r, (codeRegion base r).Contains p
  exclusive p := (reserved s).Contains p ∨ (outputBuffer s).Contains p

private theorem replay_locality {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (run : Replay bytes base s events t) {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧
      (∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p) := by
  induction run with
  | nil => exact ⟨rights, fun _ _ => rfl⟩
  | @step s t op events _ grants _ ih =>
    obtain ⟨kept, tail⟩ := ih (rights.preserved (op.permissions s))
    refine ⟨kept, fun p outside => (tail p outside).trans (op.protected_cell s p grants ?_)⟩
    apply Bool.eq_false_iff.mpr
    exact fun hit => outside (rights.write p hit)

theorem Native.locality {base : Addr} {s t : CPU} {events}
    (run : Native base s events t) {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧
      (∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => exact ⟨rights, fun _ _ => rfl, by simp⟩
  | segment step =>
    obtain ⟨kept, unchanged⟩ := replay_locality step rights
    exact ⟨kept, unchanged, step.borrowed_accesses rights⟩
  | append _ _ before after =>
    obtain ⟨middle, first, accessesA⟩ := before rights
    obtain ⟨endPerm, second, accessesB⟩ := after middle
    exact ⟨endPerm, fun p away => (second p away).trans (first p away),
      fun e appears a seen => (List.mem_append.mp appears).elim (fun h => accessesA e h a seen)
        (fun h => accessesB e h a seen)⟩

theorem build_image_sites {base : Addr} {s : CPU} (c : Invocation base s)
    (placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) s.mem) :
    ImageSites base (borrowScope base s) s := by
  refine ⟨?_, placement, ?_⟩
  · intro r
    cases r with
    | parent => exact c.parentImage
    | field k => exact c.childImage k
  · intro r j within
    apply Or.inl
    exact Or.inr (Or.inr (Or.inr ⟨r, caller_region_contains_offset (codeRegion base r)
      (placement r).window.noWrap j within⟩))

theorem execute_borrowed {base : Addr} (s : CPU) (first second : Point Montgomery) (c : Invocation base s)
    (rights : ScopedPermissions (borrowScope base s) s.mem)
    (raw : pointAt s (s.reg 10#5) = residues first) (rawSecond : pointAt s (s.reg 11#5) = residues second) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5) :
    ∃ out events, Native base s events out ∧ Result s out first second ∧
      (∀ p, ¬(borrowScope base s).exclusive p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrowScope base s) (memoryEvent a) := by
  obtain ⟨_, _, _, run, result⟩ := execute_invocation s first second c raw rawSecond link
  obtain ⟨_, unchanged, authorized⟩ := run.locality rights
  exact ⟨_, _, run, result, unchanged, authorized⟩

theorem final_result {base : Addr} {s ideal out : CPU} {first second : Point Montgomery}
    (c : Invocation base s) (result : Result s ideal first second)
    (same : BorrowAgreement (borrowScope base s).protected ideal out) : Result s out first second := by
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = ideal.reg i := by
    unfold Crypto.RISCV64.CPU.reg
    rw [same.registers]
  refine ⟨?_, (reg 2).trans result.stack, (reg 10).trans result.success, same.pc.symm.trans result.returns,
    fun i => (reg _).trans (result.restored i)⟩
  have kept (addr : Addr) (inside : (outputBuffer s).Contains addr) :
      out.mem.cells addr = ideal.mem.cells addr :=
    (same.memory addr (Or.inr (Or.inr inside))).symm
  have limb (off : Nat) (fits : off + 32 ≤ 96) :=
    Crypto.P256.PointLoad.read_limbs_on c.output.valid kept off fits
  have x : readLimbs out.mem (s.reg 12#5) = readLimbs ideal.mem (s.reg 12#5) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using limb 0 (by decide)
  have y : readLimbs out.mem (s.reg 12#5 + 32#64) = readLimbs ideal.mem (s.reg 12#5 + 32#64) :=
    limb 32 (by decide)
  have z : readLimbs out.mem (s.reg 12#5 + 64#64) = readLimbs ideal.mem (s.reg 12#5 + 64#64) :=
    limb 64 (by decide)
  have value : pointAt out (s.reg 12#5) = pointAt ideal (s.reg 12#5) := by
    unfold pointAt
    rw [x, y, z]
  exact value.trans result.value

theorem execute_sail {base : Addr} (s : CPU) (first second : Point Montgomery) (c : Invocation base s)
    (rights : ScopedPermissions (borrowScope base s) s.mem)
    (placement : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) s.mem)
    (env : MemorySchedule (borrowScope base s).protected)
    (ram : ∀ addr, (borrowScope base s).protected addr → RAMWindow addr 1)
    (raw : pointAt s (s.reg 10#5) = residues first) (rawSecond : pointAt s (s.reg 11#5) = residues second) (link : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5)
    (tick : Nat) {machine : Machine} (board : ScalarBoard machine) (view : StateAgrees machine s) :
    ∃ final out events, SailPath env tick machine s events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ Result s out first second ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (borrowScope base s) (memoryEvent a) := by
  obtain ⟨_, events, path, result, _, authorized⟩ := execute_borrowed s first second c rights raw rawSecond link
  obtain ⟨final, out, retired, related, sys, agree⟩ :=
    path.scheduled (build_image_sites c placement) rights env ram tick board view (BorrowAgreement.refl _ _)
  exact ⟨final, out, events, retired, related, sys, final_result c result agree, authorized⟩

end Crypto.P256.PointAdd.RISCV64
