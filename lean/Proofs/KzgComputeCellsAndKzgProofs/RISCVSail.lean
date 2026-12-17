import Proofs.KzgComputeCellsAndKzgProofs.RISCVRetire
import Proofs.KzgComputeCellsAndKzgProofs.RISCVFragments
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkFetch

set_option autoImplicit false

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (projection)
open Crypto.RISCV64.Linked (ExtendedOp Loaded Scheduled fetch_head)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell canExec_cells_eq allPerm_true_iff)

def wrapperProjection (raw : Nat × LeanRV64D.instruction) : Option ExtendedOp :=
  (projection raw).bind projectWrapper

private theorem wrapper_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (inside : idx < riscvInstructions.length) :
    ChunkImageDecodeAt wrapperProjection ((images 0).decoder ()) riscvInstructions machine idx := by
  obtain ⟨width, ast, op, decoded, projected, parsed⟩ := sail_certificate machine idx profile inside
  cases shape : projectWrapper op with
  | none =>
    have allAccepted : riscvInstructions.all (fun bytes => (((images 0).decoder ()) bytes).isSome) = true := by
      decide +kernel
    have member : riscvInstructions[idx]! ∈ riscvInstructions := by
      rw [getElem!_pos riscvInstructions idx inside]
      exact List.getElem_mem inside
    have accepted := List.all_eq_true.mp allAccepted riscvInstructions[idx]! member
    simp only [images, parsed, Option.bind_some, shape] at accepted
    contradiction
  | some inner =>
    exact ⟨width, ast, inner, decoded, by simp only [wrapperProjection, projected, Option.bind_some, shape],
      by simp only [images, parsed, Option.bind_some, shape]⟩

private theorem wrapper_legal {bytes : Array UInt8} {op : ExtendedOp} (inside : bytes ∈ riscvInstructions)
    (parsed : ((images 0).decoder ()) bytes = some op) :
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.valid (.core op) = true := by
  obtain ⟨full, decoded, projection⟩ := Option.bind_eq_some_iff.mp parsed
  cases full with
  | core inner =>
    obtain rfl := Option.some.inj projection
    simpa only [decoded, Option.any_some] using List.all_eq_true.mp wrapper_valid bytes inside
  | shiftLeft => contradiction

set_option maxHeartbeats 2600000 in
private theorem wrapper_operands {m : Machine} {s : CPU} {ast : LeanRV64D.instruction} {op : ExtendedOp}
    (board : ScalarBoard m) (view : StateAgrees m s) (even : s.pc.toNat % 2 = 0)
    (legal : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.valid (.core op) = true)
    (memory : OperandMemory s (op.accesses s)) (selected : wrapperProjection (op.width, ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  obtain ⟨full, decoded, projected⟩ := Option.bind_eq_some_iff.mp selected
  cases full with
  | shiftLeft => contradiction
  | core inner =>
    obtain rfl := Option.some.inj projected
    exact operands_retire (op := .core inner) board view even legal memory decoded

abbrev SailWrapper {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule wrapperProjection Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.Op.step
    Crypto.X25519.Invert.RISCV64.Op.accesses env

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem scheduled_wrapper_sail {base : Addr} {borrow : BorrowScope} {env : MemorySchedule borrow.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : Scheduled (images base) env tick s events out)
    (code : Loaded (images base) s.mem) (place : ChunkCodePlacement riscvInstructions base s.mem)
    (held : ∀ j < byteLength riscvInstructions + 2, borrow.protected (base + BitVec.ofNat 64 j))
    (data : ∀ p, borrow.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess borrow (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailWrapper env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out tag op tail fetched grants later ih =>
    cases tag
    let c := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (j : Nat) (hj : j < byteLength riscvInstructions + 2) :=
      env.preserves tick s _ (held j hj)
    have before : Loaded (images base) c.mem := by
      constructor
      · rintro ⟨⟩ j inside
        change j < byteLength riscvInstructions at inside
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells j (by omega)).symm)).trans (code.bytes () j inside)
      · rintro ⟨⟩ j inside
        change j < byteLength riscvInstructions at inside
        have same : s.mem.cells (base + BitVec.ofNat 64 j) = c.mem.cells (base + BitVec.ofNat 64 j) :=
          cells j (by omega)
        let p := base + BitVec.ofNat 64 j
        change (((c.mem.perm p).w && !(c.mem.perm p).x) = false)
        have permission : c.mem.perm p = s.mem.perm p := by
          simp only [p, Arm64.Memory.perm, ← same]
        rw [permission]
        exact code.readOnly () j inside
    have placed : ChunkCodePlacement riscvInstructions base c.mem :=
      ⟨place.window, (canExec_cells_eq _ _ _ _ cells).symm.trans place.executable, place.packed⟩
    let off := (c.pc - base).toNat
    have pc : c.pc = base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    have shape : ((images base).decode () off).bind (fun found =>
        (images base).decoder () (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (c.mem.read8 p))
          c.pc found.width)) = some op := fetched
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp shape
    have same := Option.some.inj (((images base).fetch_loaded (r := ()) before pc (c.pc - base).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (images base).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := wrapper_legal member site.decoded
    have fetchAllowed : (Access.fetch c.pc op.width).permitted c.mem = true :=
      List.all_eq_true.mp grants _ (by rw [fetch_head op c]; exact List.mem_cons_self)
    have even : c.pc.toNat % 2 = 0 := by
      change ((c.pc.toNat % 2 == 0) && c.mem.canExec c.pc op.width) = true at fetchAllowed
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp fetchAllowed).1
    obtain ⟨packed, fetchPlace⟩ := placed.site_fetch site pc even
    have cert := wrapper_certificate resumed _ rb.decode (DecodedBytes.live_chunk site (before.bytes ())).1
    obtain ⟨ast, dec, projected⟩ := certified_packed_chunk_fetched site (before.bytes ()) pc packed cert
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants, ?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next, retired, nextView, stable⟩ := wrapper_operands rb rv even legal memory projected
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace : ChunkCodePlacement riscvInstructions base (op.step c).mem := by
      refine ⟨place.window, ?_, place.packed⟩
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j fit
      rw [op.permissions]
      exact (allPerm_true_iff _ _ _ _).mp placed.executable j fit
    obtain ⟨final, run, agrees, system⟩ := ih (before.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumeStable : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec projected step run, agrees, resumeStable.trans (stable.trans system)⟩

end Crypto.Kzg.ComputeCellsAndKzgProofs.RISCV64
