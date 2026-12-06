import Proofs.Ed25519PublicKey.RISCV64FieldMulAdmission
import Proofs.Ed25519PublicKey.RISCV64PointFieldBranchAdmission
import Proofs.Ed25519PublicKey.RISCV64PointCoreFrame
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.X25519.Mul.RISCV64 (Window stackBase)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure PointByteArea (s : CPU) (base : Addr) (bytes : Nat) : Prop where
  ram : RAMWindow base bytes
  aligned : base.toNat % 8 = 0
  read : ∀ k < bytes, s.mem.canRead (base + BitVec.ofNat 64 k) 1 = true
  write : ∀ k < bytes, s.mem.canWrite (base + BitVec.ofNat 64 k) 1 = true

theorem PointByteArea.copy {s t : CPU} {base : Addr} {bytes : Nat}
    (area : PointByteArea s base bytes) (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) :
    PointByteArea t base bytes := by
  refine ⟨area.ram, area.aligned, fun _ fit => read _ _ (area.read _ fit), ?_⟩
  intro i fit
  change t.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
  rw [allPerm_eq_of_perm perm]
  exact area.write i fit

theorem PointByteArea.slice {s : CPU} {base : Addr} {bytes : Nat}
    (area : PointByteArea s base bytes) (off n : Nat) (fit : off + n ≤ bytes)
    (offAligned : off % 8 = 0) (positive : 0 < n) :
    PointByteArea s (base + BitVec.ofNat 64 off) n := by
  have small : off < 2 ^ 64 := by have h := area.ram.noWrap; omega
  have aligned : (BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, offAligned]
  refine ⟨area.ram.offset fit positive, aligned_add _ _ area.aligned aligned, ?_, ?_⟩
  · intro k lt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact area.read _ (by omega)
  · intro k lt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact area.write _ (by omega)

private theorem areaRead {s : CPU} {base : Addr} {bytes : Nat} (area : PointByteArea s base bytes) :
    s.mem.canRead base bytes = true := caller_read_of_bytes _ _ _ area.read

private theorem areaWrite {s : CPU} {base : Addr} {bytes : Nat} (area : PointByteArea s base bytes) :
    s.mem.canWrite base bytes = true := caller_write_of_bytes _ _ _ area.write

private theorem fieldSlotExtents (f : PointOperation) :
    f.slots.all (fun a => decide (a.offset % 8 = 0 ∧
      a.offset + 32 ≤ (match a with | .stack _ => f.locals | .result _ => 128))) = true := by
  cases f <;> decide +kernel

private theorem fieldSlotRoom {f : PointOperation} {s : CPU}
    (floor : PointByteArea s (s.reg 2#5 - 64#64) (64 + f.locals))
    (out : PointByteArea s (s.reg 8#5) 128)
    (arg : DataArg) (inside : arg ∈ f.slots) : PointByteArea s (arg.address s) 32 := by
  have extent := of_decide_eq_true (List.all_eq_true.mp (fieldSlotExtents f) arg inside)
  cases arg with
  | stack off =>
    change PointByteArea s (s.reg 2#5 + BitVec.ofNat 64 off) 32
    have h := floor.slice (64 + off) 32 (by
      have bound : off + 32 ≤ f.locals := extent.2
      omega) (by have align : off % 8 = 0 := extent.1; omega) (by decide)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at h
  | result off =>
    exact out.slice off 32 extent.2 extent.1 (by decide)

private theorem copyAreaToEntry {s u : CPU} {p : Addr} {bytes : Nat}
    (area : PointByteArea s p bytes) (mem : u.mem = s.mem) : PointByteArea u p bytes := by
  refine ⟨area.ram, area.aligned, ?_, ?_⟩
  · intro i fit
    rw [mem]
    exact area.read i fit
  · intro i fit
    rw [mem]
    exact area.write i fit

private theorem twiceFieldCoefficient (f : PointOperation) (i : Fin f.callCount) :
    (match (f.callAt i.val).right with
    | .data _ => true
    | .twiceCoefficient => decide (
        BitVec.ofNat 64 (callStart f i.val) +
          BitVec.ofNat 64 (((f.callAt i.val).destination.setup 10#5).width +
            ((f.callAt i.val).left.setup 11#5).width) + 0x1000#64 - 0x53c#64 = 3080#64)) = true := by
  revert i
  cases f <;> decide +kernel

structure PointCoefficientRead (s : CPU) (p : Addr) : Prop where
  ram : RAMWindow p 32
  aligned : p.toNat % 8 = 0
  read : s.mem.canRead p 32 = true

set_option maxRecDepth 8192 in
theorem pointFieldMemory_fromArgs {f : PointOperation} {base : Addr} {s : CPU}
    (i : Fin f.callCount)
    (floor : PointByteArea s (s.reg 2#5 - 64#64) (64 + f.locals))
    (out : PointByteArea s (s.reg 8#5) 128)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart f i.val))
    (coefficient : (f.callAt i.val).right = .twiceCoefficient → PointCoefficientRead s (base + 3080#64)) :
    FieldMulBytes ((f.callAt i.val).entry f s) := by
  let call := f.callAt i.val
  let u := call.entry f s
  have site : (execute call.prepare s).pc = base + BitVec.ofNat 64 call.callOffset := by
    rw [(prepare_context call s).pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun n : Nat => base + BitVec.ofNat 64 n) (preparedWidth f i)
  have entered := pointField_entered f call base s site
  have args := callSlots f i
  have src : PointByteArea u (u.reg 11#5) 32 := by
    rw [entered.lhs]
    exact copyAreaToEntry (fieldSlotRoom floor out call.left args.2.1) entered.mem
  have dst : PointByteArea u (u.reg 10#5) 32 := by
    rw [entered.dst]
    exact copyAreaToEntry (fieldSlotRoom floor out call.destination args.1) entered.mem
  have scratch : PointByteArea u (stackBase u) 64 := by
    change PointByteArea u (u.reg 2#5 - 64#64) 64
    rw [show u.reg 2#5 = _ from entered.kept 2#5 (.inl rfl)]
    have h := copyAreaToEntry (floor.slice 0 64 (by omega) (by decide) (by decide)) entered.mem
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have rhs : PointCoefficientRead u (u.reg 12#5) := by
    rw [entered.rhs]
    cases arg : call.right with
    | data slot =>
      rw [argumentRight, arg]
      have area := copyAreaToEntry (fieldSlotRoom floor out slot (args.2.2 slot arg)) entered.mem
      exact ⟨area.ram, area.aligned, areaRead area⟩
    | twiceCoefficient =>
      have width := twiceFieldCoefficient f i
      change (match call.right with
        | .data _ => true
        | .twiceCoefficient => decide (
          BitVec.ofNat 64 (callStart f i.val) +
            BitVec.ofNat 64 ((call.destination.setup 10#5).width + (call.left.setup 11#5).width) +
            0x1000#64 - 0x53c#64 = 3080#64)) = true at width
      rw [arg] at width
      have rel := of_decide_eq_true width
      have location : coefficientArgument call s = base + 3080#64 := by
        unfold coefficientArgument
        rw [pc]
        calc
          _ = base + (BitVec.ofNat 64 (callStart f i.val) +
            BitVec.ofNat 64 ((call.destination.setup 10#5).width + (call.left.setup 11#5).width) +
            0x1000#64 - 0x53c#64) := by
              simp only [BitVec.sub_eq_add_neg]
              ac_rfl
          _ = _ := congrArg (base + ·) rel
      rw [argumentRight, arg, location]
      have literal := coefficient arg
      exact ⟨literal.ram, literal.aligned, by rw [entered.mem]; exact literal.read⟩
  exact ⟨⟨⟨src.aligned, areaRead src⟩, ⟨rhs.aligned, rhs.read⟩, ⟨dst.aligned, areaWrite dst⟩,
    src.ram, rhs.ram, dst.ram⟩, areaRead scratch, areaWrite scratch, scratch.aligned, scratch.ram⟩

end Crypto.Ed25519.PublicKey.RISCV64
