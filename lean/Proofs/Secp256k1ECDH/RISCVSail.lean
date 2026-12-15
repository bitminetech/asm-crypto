import Proofs.Secp256k1PointMul.RISCVSail
import Proofs.Secp256k1LiftX.RISCVSail
import Proofs.Secp256k1PointAffine.RISCVSail
import Proofs.Secp256k1PointAdd.RISCVLinked
import Proofs.Secp256k1ECDH.RISCVLinked
import Proofs.Secp256k1ModPow.RISCVDecode
import Proofs.RISCV64.Generated.SailSecp256k1ECDHDecode
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkFetch
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op callerInstruction instruction valid operands_retire)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Scheduled fetch_head)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)

set_option maxRecDepth 42000

open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

set_option maxHeartbeats 16000000 in
private theorem valid_site {base : Addr} {r : Image} {bytes : Array UInt8} {op : Op}
    (member : bytes ∈ (imagesAt base).bytes r)
    (parsed : (imagesAt base).decoder r bytes = some op) : valid op = true := by
  have all : (((imagesAt base).bytes r).all fun chunk => ((imagesAt base).decoder r chunk).any valid) = true := by
    change (((imagesAt 0).bytes r).all fun chunk => ((imagesAt 0).decoder r chunk).any valid) = true
    cases r with
    | main => decide +kernel
    | lift sub =>
      cases sub with
      | wrapper | power => decide +kernel
      | field k => cases k <;> decide +kernel
    | multiply child =>
      cases child with
      | main => decide +kernel
      | add r | double r =>
        cases r with
        | parent => decide +kernel
        | field kind => cases kind <;> decide +kernel
    | affine sub =>
      cases sub with
      | wrapper => decide +kernel
      | leaf k => cases k <;> decide +kernel
  simpa only [parsed, Option.any] using (List.all_eq_true.mp all bytes member)

private theorem aes_on_poly (w : Nat) (ast : LeanRV64D.instruction)
    (op : Crypto.Poly1305.RISCV64.Op) (decoded : polyInstruction (w, ast) = some op) :
    aesInstruction (w, ast) = some (.core op) := by
  unfold aesInstruction
  split
  all_goals first
    | (rw [decoded]; rfl)
    | (rename_i shape
       change ast = _ at shape
       subst ast
       change (none : Option Crypto.Poly1305.RISCV64.Op) = some op at decoded
       cases decoded)

private theorem expanded_projection (w : Nat) (ast : LeanRV64D.instruction) (op : Op)
    (projected : callerInstruction (w, ast) = some op) :
    Crypto.X25519.Invert.RISCV64.instruction (w, ast) = some op := by
  unfold Crypto.X25519.Invert.RISCV64.instruction
  cases h : polyInstruction (w, ast) with
  | none => simpa only [h] using projected
  | some inner =>
    unfold callerInstruction at projected
    split at projected
    · rename_i shape
      change ast = _ at shape
      subst ast
      change (none : Option Crypto.Poly1305.RISCV64.Op) = some inner at h
      cases h
    · rw [aes_on_poly w ast inner h] at projected
      exact projected

private theorem child_projection (w : Nat) (ast : LeanRV64D.instruction) (op : Crypto.AES128CTR.RISCV64.Op)
    (projected : aesInstruction (w, ast) = some op) :
    callerInstruction (w, ast) = some (.core op) := by
  unfold callerInstruction
  split
  · rename_i shape
    change ast = _ at shape
    subst ast
    change (none : Option Crypto.AES128CTR.RISCV64.Op) = some op at projected
    cases projected
  · rw [projected]
    rfl

private theorem child_certificate {bytes : List (Array UInt8)} (h : CheckedSailImage bytes)
    (m : RegisterMachine) (i : Nat) (profile : DecodeProfile m) (inside : i < bytes.length) :
    ChunkImageDecodeAt instruction (fun chunk => (Crypto.AES128CTR.RISCV64.decodeChunk chunk).map .core) bytes m i := by
  obtain ⟨w, ast, op, decoded, projected, parsed⟩ := h.decode m profile i inside
  exact ⟨w, ast, .core op, decoded, expanded_projection _ _ _ (child_projection w ast op projected), congrArg (Option.map Op.core) parsed⟩

private theorem affine_decode (m : RegisterMachine) (base : Addr) (r : PointAffine.RISCV64.Image) (i : Nat) (profile : DecodeProfile m)
    (inside : i < ((PointAffine.RISCV64.imagesAt base).bytes r).length) :
    ChunkImageDecodeAt instruction ((PointAffine.RISCV64.imagesAt base).decoder r) ((PointAffine.RISCV64.imagesAt base).bytes r) m i := by
  cases r with
  | wrapper =>
    have here : i ∈ checkedSecp256k1PointAffineStarts := by
      rw [← Option.some.inj secp256k1pointaffineDecodeStartsComplete, List.mem_range]
      exact inside
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ := secp256k1pointaffineDecodeAtStarts m profile i here
    exact ⟨width, ast, Crypto.Secp256k1.ModPow.RISCV64.liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, Crypto.Secp256k1.ModPow.RISCV64.liftProduct],
      congrArg (Option.map Crypto.Secp256k1.ModPow.RISCV64.liftProduct) parsed⟩
  | leaf r =>
    cases r with
    | power => exact secp256k1ModPowDecode m i profile inside
    | multiply =>
      obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
        Crypto.Ed25519.ScalarMul.RISCV64.sail_certificate m i profile inside
      exact ⟨width, ast, Crypto.Secp256k1.ModPow.RISCV64.liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, Crypto.Secp256k1.ModPow.RISCV64.liftProduct],
        congrArg (Option.map Crypto.Secp256k1.ModPow.RISCV64.liftProduct) parsed⟩


private theorem caller_certificate {bytes : List (Array UInt8)} {decode : Array UInt8 → Option Op}
    {m : RegisterMachine} {i : Nat} (cert : ChunkImageDecodeAt callerInstruction decode bytes m i) :
    ChunkImageDecodeAt instruction decode bytes m i := by
  obtain ⟨w, ast, op, decoded, projected, parsed⟩ := cert
  exact ⟨w, ast, op, decoded, expanded_projection w ast op projected, parsed⟩

private theorem lift_decode (m : RegisterMachine) (base : Addr) (r : LiftX.RISCV64.Image) (i : Nat) (profile : DecodeProfile m)
    (inside : i < ((LiftX.RISCV64.imagesAt base).bytes r).length) :
    ChunkImageDecodeAt instruction ((LiftX.RISCV64.imagesAt base).decoder r) ((LiftX.RISCV64.imagesAt base).bytes r) m i := by
  cases r with
  | wrapper =>
    have here : i ∈ checkedSecp256k1LiftXStarts := by
      rw [← Option.some.inj secp256k1liftxDecodeStartsComplete, List.mem_range]
      exact inside
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ := secp256k1liftxDecodeAtStarts m profile i here
    exact ⟨width, ast, liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, liftProduct],
      congrArg (Option.map liftProduct) parsed⟩
  | power => exact secp256k1ModPowDecode m i profile inside
  | field k =>
    have cert := (PointAdd.RISCV64.Routine.field k).verified
    cases k with
    | add | sub => exact child_certificate cert m i profile inside
    | mul =>
      obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
        Crypto.Ed25519.ScalarMul.RISCV64.sail_certificate m i profile inside
      exact ⟨width, ast, liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, liftProduct],
        congrArg (Option.map liftProduct) parsed⟩

private theorem linked_decode (m : RegisterMachine) (base : Addr) (r : Image) (i : Nat)
    (profile : DecodeProfile m) (inside : i < ((imagesAt base).bytes r).length) :
    ChunkImageDecodeAt instruction ((imagesAt base).decoder r) ((imagesAt base).bytes r) m i := by
  cases r with
  | main =>
    have here : i ∈ checkedSecp256k1ECDHStarts := by
      rw [← Option.some.inj secp256k1ecdhDecodeStartsComplete, List.mem_range]
      exact inside
    exact caller_certificate (secp256k1ecdhDecodeAtStarts m profile i here)
  | lift child => exact lift_decode m (liftBase base) child i profile inside
  | multiply child =>
    cases child with
    | main =>
      have here : i ∈ checkedSecp256k1PointMulStarts := by
        rw [← Option.some.inj secp256k1pointmulDecodeStartsComplete, List.mem_range]
        exact inside
      exact caller_certificate (secp256k1pointmulDecodeAtStarts m profile i here)
    | add child => exact child_certificate child.verified m i profile inside
    | double child => exact child_certificate child.verified m i profile inside
  | affine child => exact affine_decode m (affineBase base) child i profile inside

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule instruction Op.width Op.step Op.accesses env

theorem scheduled_transfer_preserves_system {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : Scheduled (imagesAt base) env tick s events out) (code : Loaded (imagesAt base) s.mem)
    (place : ∀ r : Image, ChunkCodePlacement ((imagesAt base).bytes r) ((imagesAt base).address r) s.mem)
    (held : ∀ (r : Image) (j : Nat), j < byteLength ((imagesAt base).bytes r) + 2 →
      scope.protected ((imagesAt base).address r + BitVec.ofNat 64 j))
    (data : ∀ p, scope.protected p → RAMWindow p 1)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil .., view, fun _ _ => rfl⟩
  | @step tick s out r op tail fetched grants later ih =>
    let c := s.write (env.advance tick s)
    let resumed := resumeRAM m c.mem
    have rb : ScalarBoard resumed := board.replaceRAM _
    have rv : StateAgrees resumed c := resumeRAM_registers m s _ view.regs
    have cells (rt : Image) (j : Nat) (hj : j < byteLength ((imagesAt base).bytes rt) + 2) :=
      env.preserves tick s _ (held rt j hj)
    have code' : Loaded (imagesAt base) c.mem := by
      refine ⟨?_, ?_⟩
      · intro rt j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
          (code.bytes rt j hj)
      · intro rt j hj
        have same := cells rt j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly rt j hj
    have placed (rt : Image) : ChunkCodePlacement ((imagesAt base).bytes rt) ((imagesAt base).address rt) c.mem :=
      ⟨(place rt).window, (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
        (place rt).executable, (place rt).packed⟩
    let off := (c.pc - (imagesAt base).address r).toNat
    have position : c.pc = (imagesAt base).address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((Images.fetch_loaded code' position
      (c.pc - (imagesAt base).address r).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (imagesAt base).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := valid_site member site.decoded
    have fetch : Access.fetch c.pc op.width ∈ op.accesses c := by
      rw [fetch_head]
      exact List.mem_cons_self
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ fetch)).1
    obtain ⟨packed, fetchPlace⟩ := (placed r).site_fetch site position even
    have certHere := linked_decode resumed base r _ rb.decode (DecodedBytes.live_chunk site (code'.bytes r)).1
    obtain ⟨ast, dec, proj⟩ := certified_packed_chunk_fetched site (code'.bytes r) position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants, ?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next, retired, nextView, stable⟩ := operands_retire rb rv even legal memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace (rt : Image) :
        ChunkCodePlacement ((imagesAt base).bytes rt) ((imagesAt base).address rt) (op.step c).mem := by
      refine ⟨(place rt).window, ?_, (place rt).packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (placed rt).executable j hj
    obtain ⟨final, run, agree, system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

end Crypto.Secp256k1.ECDH.RISCV64
