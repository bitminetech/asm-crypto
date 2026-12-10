import Proofs.BlsG1Uncompress.RISCVLinkedImages
import Proofs.BlsFpPow.RISCVStandardPlatform

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Keccak256 (DecodedBytes decodedBytes instructionAt)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Baseline (BorrowScope)

private abbrev Scalar := Crypto.P256.ModAdd.RISCV64.Linked.Replay
private abbrev ScalarOp := Crypto.AES128CTR.RISCV64.Op
private abbrev PolyOp := Crypto.Poly1305.RISCV64.Op

def Fixed (r : Reg) : Prop := r = 3#5 ∨ r = 4#5

private abbrev ScalarSafe (bytes : List (Array UInt8)) (r : Reg) :=
  (bytes.all fun b => (Crypto.AES128CTR.RISCV64.decodeChunk b).any fun op =>
    decide (op.registerTarget ≠ some r)) = true

private abbrev PolySafe (bytes : List (Array UInt8)) (r : Reg) :=
  (bytes.all fun b => (Crypto.Poly1305.RISCV64.decodeChunk b).any fun op =>
    decide (op.target ≠ some r)) = true

private theorem scalar_op_fixed {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : ScalarOp}
    (loaded : Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base s.mem)
    (fetched : Crypto.P256.ModAdd.RISCV64.Linked.fetch bytes base s = some op)
    (r : Reg) (safe : ScalarSafe bytes r) : (op.step s).reg r = s.reg r := by
  open Crypto.P256.ModAdd.RISCV64.Linked in
  obtain ⟨site⟩ := decoded_bytes (fetch_instruction loaded fetched)
  have listed : site.bytes ∈ bytes :=
    (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
  apply op.keeps_register
  exact of_decide_eq_true (by simpa only [site.decoded, Option.any_some] using List.all_eq_true.mp safe site.bytes listed)

private theorem poly_decoded {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : PolyOp}
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes base s)
    (fetched : Crypto.Poly1305.RISCV64.fetch bytes base s = some op) :
    Nonempty (DecodedBytes Crypto.Poly1305.RISCV64.decodeChunk Crypto.Poly1305.RISCV64.Op.width bytes 0 (s.pc - base).toNat op) := by
  open Crypto.Poly1305.RISCV64 in
  have found : Crypto.Poly1305.RISCV64.decodeAt bytes (s.pc - base).toNat = some op := by
    generalize parsed : Crypto.Poly1305.RISCV64.decodeAt bytes (s.pc - base).toNat = option
    cases option with
    | none =>
      unfold Crypto.Poly1305.RISCV64.fetch at fetched
      rw [parsed] at fetched
      contradiction
    | some expected =>
      have pc : s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat := (address_reconstruct _ _).symm
      exact (Crypto.Poly1305.RISCV64.fetch_loaded loaded pc (BitVec.isLt _) parsed).symm.trans fetched
  unfold Crypto.Poly1305.RISCV64.decodeAt instructionAt at found
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = ((s.pc - base).toNat, op) :=
    Prod.ext (by simpa using List.find?_some selected) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some selected
  rw [site] at present
  unfold Crypto.Poly1305.RISCV64.decoded at scanned
  exact decodedBytes scanned present

private theorem poly_op_fixed {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : PolyOp}
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes base s)
    (fetched : Crypto.Poly1305.RISCV64.fetch bytes base s = some op)
    (r : Reg) (safe : PolySafe bytes r) : (op.step s).reg r = s.reg r := by
  obtain ⟨site⟩ := poly_decoded loaded fetched
  have listed : site.bytes ∈ bytes :=
    (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
  apply op.keeps_register
  exact of_decide_eq_true (by simpa only [site.decoded, Option.any_some] using List.all_eq_true.mp safe site.bytes listed)

private theorem wrapper_fixed (r : Reg) (fixed : Fixed r) : ScalarSafe riscvInstructions r := by
  rcases fixed with rfl | rfl <;> decide +kernel

private theorem poly_child_fixed {base addr : Addr} {bytes : List (Array UInt8)}
    (member : (bytes, addr) ∈ linkedPolyChildren base) (r : Reg) (fixed : Fixed r) : PolySafe bytes r := by
  simp only [linkedPolyChildren, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h <;>
    rcases h with ⟨⟩ <;>
    rcases fixed with rfl | rfl <;> decide +kernel

private theorem scalar_child_fixed {base addr : Addr} {bytes : List (Array UInt8)}
    (member : (bytes, addr) ∈ linkedScalarChildren base) (r : Reg) (fixed : Fixed r) : ScalarSafe bytes r := by
  simp only [linkedScalarChildren, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h <;> rcases h with ⟨⟩ <;>
    rcases fixed with rfl | rfl <;> decide +kernel

private theorem scalar_replay_fixed {bytes : List (Array UInt8)} {addr : Addr} {s t : CPU}
    {events : List (List Access)} (run : Scalar bytes addr s events t) {sc : BorrowScope}
    (image : CodeImage sc bytes addr s) (r : Reg) (safe : ScalarSafe bytes r) :
    t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step s t op events fetched granted _ ih =>
    have one : Scalar bytes addr s [op.accesses s] (op.step s) := .step fetched granted (.nil _)
    have instanceReplay : StandardMixedReplay 0 [] [(bytes, addr)] s [op.accesses s] (op.step s) := by
      simpa only [List.append_nil] using StandardMixedReplay.scalar (base := 0) (polyChildren := [])
        (scalarChildren := [(bytes, addr)]) (by simp) one (.nil _)
    have extended : ExtendedReplay 0 [] [(bytes, addr)] s [op.accesses s] (op.step s) := by
      simpa only [List.append_nil] using ExtendedReplay.mixed instanceReplay (.nil _)
    obtain ⟨loaded, executable⟩ := extended.keeps_executable_image image.loaded image.placed.executable
    exact (ih ⟨loaded, ⟨image.placed.window, executable, image.placed.packed⟩, image.held⟩).trans
      (scalar_op_fixed image.loaded fetched r safe)

private theorem linked_replay_fixed {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay base (linkedPolyChildren base) s events t) {sc : BorrowScope}
    (images : Images sc base (linkedPolyChildren base) (linkedScalarChildren base) s)
    (r : Reg) (fixed : Fixed r) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @wrapper s t op events fetched granted _ ih =>
    have one : Replay base s [op.accesses s] (op.step s) := .step fetched granted (.nil _)
    exact (ih (images.after_linked one.linked)).trans
      (scalar_op_fixed images.wrapper.loaded fetched r (wrapper_fixed r fixed))
  | @child s t op events bytes addr member fetched granted _ ih =>
    have one : LinkedReplay base (linkedPolyChildren base) s [op.accesses s] (op.step s) :=
      .child member fetched granted (.nil _)
    exact (ih (images.after_linked one)).trans
      (poly_op_fixed (images.poly bytes addr member).loaded fetched r (poly_child_fixed member r fixed))

private theorem poly_replay_fixed {bytes : List (Array UInt8)} {addr : Addr} {s t : CPU}
    {events : List (List Access)} {ops : List PolyOp}
    (run : Crypto.Poly1305.RISCV64.Replay bytes addr s ops events t)
    (loaded : Crypto.Poly1305.RISCV64.loaded bytes addr s)
    (executable : s.mem.canExec addr (Crypto.Keccak256.byteLength bytes + 2) = true)
    (r : Reg) (safe : PolySafe bytes r) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step s t op ops events fetched granted _ ih =>
    have one : LinkedReplay 0 [(bytes, addr)] s [op.accesses s] (op.step s) :=
      .child (by simp) fetched granted (.nil _)
    obtain ⟨next, exec⟩ := one.keeps_executable_image loaded executable
    exact (ih next exec).trans (poly_op_fixed loaded fetched r safe)

private theorem sqrt_replay_fixed {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Crypto.BlsFpSqrt.RISCV64.Standard.Native base s events t)
    (r : Reg) (fixed : Fixed r) : t.reg r = s.reg r := by
  have safe (i : Crypto.BlsFpSqrt.RISCV64.Standard.Image) : PolySafe i.bytes r := by
    cases i <;> rcases fixed with rfl | rfl <;> decide +kernel
  induction run with
  | done => rfl
  | block i loaded placement front _ ih =>
    exact ih.trans (poly_replay_fixed front loaded placement.executable r (safe i))
  | power front _ ih => exact ih.trans (front.platform r fixed)

private theorem mixed_replay_fixed {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : StandardMixedReplay base (linkedPolyChildren base) (linkedScalarChildren base) s events t)
    {sc : BorrowScope} (images : Images sc base (linkedPolyChildren base) (linkedScalarChildren base) s)
    (r : Reg) (fixed : Fixed r) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | poly front _ ih =>
    exact (ih (images.after_linked front)).trans (linked_replay_fixed front images r fixed)
  | @scalar s mid out a b bytes addr member front _ ih =>
    have one : ExtendedReplay base (linkedPolyChildren base) (linkedScalarChildren base) s a mid := by
      simpa only [List.append_nil] using ExtendedReplay.mixed (StandardMixedReplay.scalar member front (.nil _)) (.nil _)
    exact (ih (images.after_extended one)).trans
      (scalar_replay_fixed front (images.scalar bytes addr member) r (scalar_child_fixed member r fixed))

theorem ExtendedReplay.fixed_register {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : ExtendedReplay base (linkedPolyChildren base) (linkedScalarChildren base) s events t)
    {sc : BorrowScope} (images : Images sc base (linkedPolyChildren base) (linkedScalarChildren base) s)
    (r : Reg) (fixed : Fixed r) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @mixed s mid out a b front _ ih =>
    have one : ExtendedReplay base (linkedPolyChildren base) (linkedScalarChildren base) s a mid := by
      simpa only [List.append_nil] using ExtendedReplay.mixed front (.nil _)
    exact (ih (images.after_extended one)).trans (mixed_replay_fixed front images r fixed)
  | @sqrt s mid out a b front _ ih =>
    have one : ExtendedReplay base (linkedPolyChildren base) (linkedScalarChildren base) s a mid := by
      simpa only [List.append_nil] using ExtendedReplay.sqrt front (.nil _)
    exact (ih (images.after_extended one)).trans (sqrt_replay_fixed front r fixed)

end Crypto.BlsG1Uncompress.RISCV64
