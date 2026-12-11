import Proofs.X25519MulStandard.RISCV64Program
import Proofs.Poly1305.RISCV64Fragments
import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Addr Reg Access InRegion Width)
open Crypto.Poly1305.RISCV64 (Op DataGrants)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

structure Window where
  reg : Reg
  bytes : Nat
  write : Bool
  deriving DecidableEq

def Window.permitted (w : Window) (s : CPU) : Prop :=
  (s.reg w.reg).toNat % 8 = 0 ∧
    (if w.write then s.mem.canWrite (s.reg w.reg) w.bytes = true
      else s.mem.canRead (s.reg w.reg) w.bytes = true)

def Window.matches (w : Window) (write : Bool) (r : Reg) (size : Width) (off : Addr) : Bool :=
  decide (w.reg = r ∧ w.write = write ∧ size = .double ∧ off.toNat + 8 ≤ w.bytes ∧ off.toNat % 8 = 0)

def fitsWindow (windows : List Window) : Op → Bool
  | .core (.core (.scalar ⟨.load size _ r off, _⟩)) => windows.any (fun w => w.matches false r size off)
  | .core (.core (.scalar ⟨.store size _ r off, _⟩)) => windows.any (fun w => w.matches true r size off)
  | _ => true

def keepsWindows (windows : List Window) (op : Op) : Bool :=
  windows.all (fun w => decide (op.target ≠ some w.reg))

theorem grant_after {windows : List Window} {op : Op} {s : CPU}
    (fit : keepsWindows windows op = true) (grants : ∀ w ∈ windows, w.permitted s) :
    ∀ w ∈ windows, w.permitted (op.step s) := by
  rintro ⟨register, bytes, writing⟩ member
  have kept := op.keeps_register s register (of_decide_eq_true (List.all_eq_true.mp fit _ member))
  have before := grants _ member
  have memory := op.memory_grants s (s.reg register) bytes
  cases writing
  · change ((op.step s).reg register).toNat % 8 = 0 ∧
      (op.step s).mem.canRead ((op.step s).reg register) bytes = true
    rw [kept]
    exact ⟨before.1, memory.2 before.2⟩
  · change ((op.step s).reg register).toNat % 8 = 0 ∧
      (op.step s).mem.canWrite ((op.step s).reg register) bytes = true
    rw [kept]
    exact ⟨before.1, memory.1.trans before.2⟩

private theorem format_read {s : CPU} {windows : List Window} {base : Reg} {off : Addr} {size : Width}
    (ok : windows.any (fun w => w.matches false base size off) = true)
    (permissions : ∀ w ∈ windows, w.permitted s) :
    (Access.read (s.reg base + off) size).permitted s.mem = true := by
  obtain ⟨w, hit, found⟩ := List.any_eq_true.mp ok
  simp only [Window.matches, decide_eq_true_eq] at found
  obtain ⟨rfl, read, rfl, len, offAligned⟩ := found
  have within : InRegion (s.reg w.reg) w.bytes (s.reg w.reg + off) .double :=
    ⟨off.toNat, len, offAligned, by simp⟩
  have grant := permissions w hit
  exact within.permitted_read grant.1 (by simpa [read] using grant.2)

private theorem format_write {s : CPU} {windows : List Window} {base : Reg} {off : Addr} {size : Width}
    (ok : windows.any (fun w => w.matches true base size off) = true)
    (permissions : ∀ w ∈ windows, w.permitted s) :
    (Access.write (s.reg base + off) size).permitted s.mem = true := by
  obtain ⟨w, hit, found⟩ := List.any_eq_true.mp ok
  simp only [Window.matches, decide_eq_true_eq] at found
  obtain ⟨rfl, write, rfl, len, offAligned⟩ := found
  have within : InRegion (s.reg w.reg) w.bytes (s.reg w.reg + off) .double :=
    ⟨off.toNat, len, offAligned, by simp⟩
  have grant := permissions w hit
  exact within.permitted_write grant.1 (by simpa [write] using grant.2)

theorem data_granted (s : CPU) (op : Op) (windows : List Window)
    (fit : fitsWindow windows op = true) (permissions : ∀ w ∈ windows, w.permitted s) :
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true := by
  cases op with
  | core op =>
    cases op with
    | core inner =>
      cases inner with
      | scalar ins =>
        obtain ⟨work, n⟩ := ins
        cases work <;> try simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
          Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses]
        case load w r ptr off =>
          have read := format_read (s := s) (base := ptr) (size := w) (off := off) fit permissions
          simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
            Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, read]
        case store w r ptr off =>
          have write := format_write (s := s) (base := ptr) (size := w) (off := off) fit permissions
          simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
            Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width,
            Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, write]
      | sub | lui | jal => simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width]
    | addImmediateWord => simp [Op.accesses, Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.width]
  | mul | sltu => simp [Op.accesses]

theorem grants_of_windows (s : CPU) (ops : List Op) (windows : List Window)
    (statics : ops.all (fun op => fitsWindow windows op && keepsWindows windows op) = true)
    (permissions : ∀ w ∈ windows, w.permitted s) : DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at statics
    obtain ⟨⟨fit, frame⟩, more⟩ := statics
    exact ⟨data_granted s op windows fit permissions, ih _ more (grant_after frame permissions)⟩

end Crypto.X25519.Mul.Standard.RISCV64
