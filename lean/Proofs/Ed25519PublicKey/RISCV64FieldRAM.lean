import Proofs.Ed25519PublicKey.RISCV64SegmentFromText
import Proofs.X25519Mul.RISCV64Native

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Width)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.X25519.Mul.RISCV64 (Window fitsWindow keepsWindows grant_after data_granted)

private theorem stepDataWindow (s : CPU) (op : Op) (windows : List Window)
    (fit : fitsWindow windows op = true)
    (a : Access) (data : a ∈ (op.accesses s).drop 1) :
    ∃ (write : Bool) (base : Reg) (size : Width) (off : Addr),
      windows.any (fun w => w.matches write base size off) = true ∧
      a = if write then .write (s.reg base + off) size else .read (s.reg base + off) size := by
  cases op with
  | core op =>
    cases op with
    | core inner =>
      cases inner with
      | scalar ins =>
        obtain ⟨work, n⟩ := ins
        cases work <;> try simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
          Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses] at data
        case load w r ptr off =>
          rw [data]
          exact ⟨false, ptr, w, off, fit, rfl⟩
        case store w r ptr off =>
          rw [data]
          exact ⟨true, ptr, w, off, fit, rfl⟩
      | sub | lui | jal => simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width] at data
    | addImmediateWord => simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.width] at data
  | mul | sltu => simp [Op.accesses] at data

private theorem nextRAM {windows : List Window} {op : Op} {s : CPU}
    (holds : keepsWindows windows op = true) (ram : ∀ w ∈ windows, RAMWindow (s.reg w.reg) w.bytes) :
    ∀ w ∈ windows, RAMWindow ((op.step s).reg w.reg) w.bytes := by
  intro w member
  have kept := op.keeps_register s w.reg (of_decide_eq_true (List.all_eq_true.mp holds _ member))
  rw [kept]
  exact ram w member

theorem dataRAMOfWindows (s : CPU) (code : List Op) (windows : List Window)
    (statics : code.all (fun op => fitsWindow windows op && keepsWindows windows op) = true)
    (ram : ∀ w ∈ windows, RAMWindow (s.reg w.reg) w.bytes)
    (a : Access) (data : a ∈ dataEvents code s) :
    RAMWindow a.span.1 a.span.2 := by
  induction code generalizing s with
  | nil => cases data
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at statics
    rw [dataEvents, List.mem_append] at data
    rcases data with first | next
    · obtain ⟨write, base, size, off, fit, event⟩ := stepDataWindow s op windows statics.1.1 a first
      obtain ⟨w, member, flags⟩ := List.any_eq_true.mp fit
      simp only [Window.matches, decide_eq_true_eq] at flags
      obtain ⟨rfl, _, rfl, len, _⟩ := flags
      have h := (ram w member).offset (k := off.toNat) (size := 8) len (by decide)
      cases write <;> rw [event] <;> simpa only [if_pos rfl, if_neg Bool.false_ne_true, Access.span, Width.bytes,
        BitVec.ofNat_toNat] using h
    · exact ih _ statics.2 (nextRAM statics.1.2 ram) next

theorem dataPermissionsOfWindows (s : CPU) (code : List Op) (windows : List Window)
    (statics : code.all (fun op => fitsWindow windows op && keepsWindows windows op) = true)
    (permissions : ∀ w ∈ windows, w.permitted s)
    (a : Access) (data : a ∈ dataEvents code s) : a.permitted s.mem = true := by
  generalize memEq : s.mem = mem at permissions ⊢
  have permissionShape :
      ∀ w ∈ windows, w.permitted { s with mem := mem } := by
    rw [← memEq]
    exact permissions
  clear permissions memEq
  induction code generalizing s with
  | nil => cases data
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at statics
    rw [dataEvents, List.mem_append] at data
    rcases data with first | next
    · obtain ⟨write, base, size, off, fit, event⟩ := stepDataWindow s op windows statics.1.1 a first
      obtain ⟨w, member, flags⟩ := List.any_eq_true.mp fit
      simp only [Window.matches, decide_eq_true_eq] at flags
      obtain ⟨rfl, eqWrite, rfl, len, align⟩ := flags
      have within : Crypto.RISCV64.InRegion (s.reg w.reg) w.bytes (s.reg w.reg + off) .double :=
        ⟨off.toNat, len, align, by simp⟩
      have allowed := permissionShape w member
      cases write
      · rw [event, if_neg Bool.false_ne_true]
        exact within.permitted_read allowed.1 (by simpa [Window.permitted, eqWrite] using allowed.2)
      · rw [event, if_pos rfl]
        exact within.permitted_write allowed.1 (by simpa [Window.permitted, eqWrite] using allowed.2)
    · refine ih (op.step s) statics.2 next ?_
      intro w member
      have kept := op.keeps_register s w.reg
        (of_decide_eq_true (List.all_eq_true.mp statics.1.2 w member))
      have allowed := permissionShape w member
      change ((op.step s).reg w.reg).toNat % 8 = 0 ∧
        (if w.write then mem.canWrite ((op.step s).reg w.reg) w.bytes = true
          else mem.canRead ((op.step s).reg w.reg) w.bytes = true)
      rw [kept]
      exact allowed

end Crypto.Ed25519.PublicKey.RISCV64
