import Proofs.BlsG1Uncompress.RISCVExtendedReplay
import Proofs.BlsG1Uncompress.RISCVStandardMixedFrame
import Proofs.BlsFpPow.RISCVStandardWindows

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)

private theorem poly_readonly {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op ops events fetched grants tail ih =>
    have first := op.protected_cell s p grants readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

private theorem pow_serial_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Serial base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op off events decoded pc loaded placed grants tail ih =>
    have first := op.protected_cell s p grants.permitted readonly
    have next : let perm := (op.step s).mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [op.permissions s] using readonly
    exact (ih next).trans first

private theorem pow_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | @wrapper s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.keeps_permission p] using readonly
    exact (ih next).trans (pow_serial_readonly front p readonly)
  | @product s mid out a b image placement front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm front p] using readonly
    exact (ih next).trans (poly_readonly front p readonly)

private theorem sqrt_readonly {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpSqrt.RISCV64.Standard.Native base s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | @block s mid out a b ops image loaded placement front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm front p] using readonly
    exact (ih next).trans (poly_readonly front p readonly)
  | @power s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (pow_readonly front p readonly)

theorem ExtendedReplay.perm {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | mixed front tail ih => exact ih.trans (front.perm p)
  | sqrt front tail ih => exact ih.trans (front.perm p)

theorem ExtendedReplay.readonly_cell {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : let perm := s.mem.perm p; (perm.w && !perm.x) = false) : t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @mixed s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (front.readonly_cell p readonly)
  | @sqrt s mid out a b front tail ih =>
    have next : let perm := mid.mem.perm p; (perm.w && !perm.x) = false := by
      simpa only [front.perm p] using readonly
    exact (ih next).trans (sqrt_readonly front p readonly)

theorem ExtendedReplay.keeps_wrapper {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (image : CodeLoadedAt base s) (entry : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base s) :
    CodeLoadedAt base t ∧ Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base t := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (·.x) base (Crypto.Keccak256.byteLength riscvInstructions)
  refine ⟨?_, ⟨entry.align, ?_⟩⟩
  · constructor
    · intro i inside
      have cell := run.readonly_cell (base + BitVec.ofNat 64 i) (image.readOnly i inside)
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (image.bytes i inside)
    · intro i inside
      simpa only [run.perm] using image.readOnly i inside
  · simpa only [Arm64.Memory.canExec, same] using entry.executable


private theorem poly_access {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @step s t op ops events fetched grants tail ih =>
    exact ih ((Crypto.AES128CTR.RISCV64.Op.core op).permitted_after s a allowed)

private theorem pow_op_access (op : Crypto.BlsFpPow.RISCV64.Op) (s : CPU) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted (op.step s).mem = true := by
  cases a with
  | fetch p n =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) p n
    simpa only [Access.permitted, Arm64.Memory.canExec, same] using allowed
  | write p w =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x) p w.bytes
    simpa only [Access.permitted, Arm64.Memory.canWrite, same] using allowed
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, Crypto.BlsFpPow.RISCV64.Standard.Op.keeps_read op s p w.bytes allowed.2⟩

private theorem pow_serial_access {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Serial base s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @step s t op off events decoded pc loaded placed grants tail ih =>
    exact ih (pow_op_access op s a allowed)

private theorem pow_access {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | done => exact allowed
  | wrapper front tail ih => exact ih (pow_serial_access front a allowed)
  | product image placement front tail ih => exact ih (poly_access front a allowed)

private theorem sqrt_access {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpSqrt.RISCV64.Standard.Native base s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | done => exact allowed
  | block image loaded placement front tail ih => exact ih (poly_access front a allowed)
  | power front tail ih => exact ih (pow_access front a allowed)

theorem StandardMixedReplay.keeps_access {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : StandardMixedReplay base polyChildren scalarChildren s events t)
    (a : Access) (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  have scalar {bytes : List (Array UInt8)} {addr : Addr} {u v : CPU} {ev : List (List Access)}
      (path : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr u ev v)
      (grant : a.permitted u.mem = true) : a.permitted v.mem = true := by
    induction path with
    | nil => exact grant
    | @step u v op ev fetched grants tail ih => exact ih (op.permitted_after u a grant)
  induction run with
  | nil => exact allowed
  | poly front tail ih => exact ih (front.keeps_access a allowed)
  | scalar member front tail ih => exact ih (scalar front allowed)

theorem ExtendedReplay.keeps_access {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (a : Access) (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | mixed front tail ih => exact ih (front.keeps_access a allowed)
  | sqrt front tail ih => exact ih (sqrt_access front a allowed)


theorem ExtendedReplay.keeps_read_byte {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (allowed : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
  have grant : (Access.read p .byte).permitted s.mem = true := by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using allowed
  have result := run.keeps_access (Access.read p .byte) grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using result

theorem ExtendedReplay.keeps_write {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canWrite p n = true) : t.mem.canWrite p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (fun p => p.w && !p.x) p n
  simpa only [Arm64.Memory.canWrite, same] using allowed

theorem ExtendedReplay.keeps_exec {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (p : Addr) (n : Nat) (allowed : s.mem.canExec p n = true) : t.mem.canExec p n = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm run.perm (·.x) p n
  simpa only [Arm64.Memory.canExec, same] using allowed

theorem ExtendedReplay.readonly_word {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : ∀ i : Fin 8, let perm := s.mem.perm (p + BitVec.ofNat 64 i.val); (perm.w && !perm.x) = false) :
    t.mem.read64 p = s.mem.read64 p := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact run.readonly_cell _ (readonly i)

theorem ExtendedReplay.readonly_limbs {base : Addr} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} (run : ExtendedReplay base polyChildren scalarChildren s events t) (p : Addr)
    (readonly : ∀ i < 48, let perm := s.mem.perm (p + BitVec.ofNat 64 i); (perm.w && !perm.x) = false) :
    Crypto.BlsFpMul.RISCV64.readLimbs t.mem p = Crypto.BlsFpMul.RISCV64.readLimbs s.mem p := by
  have each (off : Nat) (fits : off + 8 ≤ 48) :
      t.mem.read64 (p + BitVec.ofNat 64 off) = s.mem.read64 (p + BitVec.ofNat 64 off) := by
    apply run.readonly_word
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact readonly (off + i.val) (by have := i.isLt; omega)
  simp only [Crypto.BlsFpMul.RISCV64.readLimbs]
  have first := each 0 (by omega)
  simp only [BitVec.add_zero] at first
  rw [first, each 8 (by omega), each 16 (by omega), each 24 (by omega), each 32 (by omega), each 40 (by omega)]


theorem ExtendedReplay.keeps_executable_image {base imageBase : Addr}
    {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    {s t : CPU} {events : List (List Access)} {bytes : List (Array UInt8)}
    (run : ExtendedReplay base polyChildren scalarChildren s events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes imageBase s)
    (executable : s.mem.canExec imageBase (Crypto.Keccak256.byteLength bytes + 2) = true) :
    Crypto.Poly1305.RISCV64.loaded bytes imageBase t ∧
      t.mem.canExec imageBase (Crypto.Keccak256.byteLength bytes + 2) = true := by
  refine ⟨?_, run.keeps_exec _ _ executable⟩
  intro i inside
  have exec : (s.mem.perm (imageBase + BitVec.ofNat 64 i)).x = true := by
    have rights := (Crypto.ARM64.Imported.allPerm_true_iff s.mem (·.x) imageBase
      (Crypto.Keccak256.byteLength bytes + 2)).mp executable
    exact rights i (by omega)
  have readonly : let perm := s.mem.perm (imageBase + BitVec.ofNat 64 i); (perm.w && !perm.x) = false := by
    simp only [exec, Bool.not_true, Bool.and_false]
  have cell := run.readonly_cell _ readonly
  exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (loaded i inside)


end Crypto.BlsG1Uncompress.RISCV64
