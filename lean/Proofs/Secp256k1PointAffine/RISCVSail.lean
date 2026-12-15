import Proofs.Secp256k1PointAffine.RISCVLinked
import Proofs.Secp256k1ModPow.RISCVDecode
import Proofs.RISCV64.Generated.SailSecp256k1PointAffineDecode
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkFetch
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.X25519.Invert.RISCV64 (Op instruction valid operands_retire)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Scheduled fetch_head)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)

set_option maxRecDepth 42000

private theorem valid_lifted {chunks : List (Array UInt8)} {bytes : Array UInt8} {op : Op}
    (all : (chunks.all fun chunk => (Crypto.Poly1305.RISCV64.decodeChunk chunk).any validPoly) = true)
    (member : bytes ∈ chunks)
    (parsed : (Crypto.Poly1305.RISCV64.decodeChunk bytes).map liftProduct = some op) : valid op = true := by
  have accepted := List.all_eq_true.mp all bytes member
  obtain ⟨poly, decoded, lift⟩ := Option.map_eq_some_iff.mp parsed
  subst op
  change validPoly poly = true
  simpa only [decoded, Option.any] using accepted

private theorem valid_site {base : Addr} {r : Image} {bytes : Array UInt8} {op : Op}
    (member : bytes ∈ (imagesAt base).bytes r)
    (parsed : (imagesAt base).decoder r bytes = some op) : valid op = true := by
  cases r with
  | wrapper =>
    have all : (PointAffineImage.RISCV64.instructions.all fun chunk =>
        (Crypto.Poly1305.RISCV64.decodeChunk chunk).any validPoly) = true := by decide +kernel
    exact valid_lifted all member parsed
  | leaf r =>
    cases r with
    | power =>
      have all : (Crypto.Secp256k1.ModPow.RISCV64.instructions.all fun chunk =>
          (Crypto.Secp256k1.ModPow.RISCV64.decodeChunk chunk).any valid) = true := by decide +kernel
      have accepted := List.all_eq_true.mp all bytes member
      change Crypto.Secp256k1.ModPow.RISCV64.decodeChunk bytes = some op at parsed
      simpa only [parsed, Option.any] using accepted
    | multiply => exact valid_lifted Crypto.Ed25519.ScalarMul.RISCV64.operand_forms member parsed

private theorem linked_decode (m : RegisterMachine) (base : Addr) (r : Image) (i : Nat) (profile : DecodeProfile m)
    (inside : i < ((imagesAt base).bytes r).length) :
    ChunkImageDecodeAt instruction ((imagesAt base).decoder r) ((imagesAt base).bytes r) m i := by
  cases r with
  | wrapper =>
    have here : i ∈ checkedSecp256k1PointAffineStarts := by
      rw [← Option.some.inj secp256k1pointaffineDecodeStartsComplete, List.mem_range]
      exact inside
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ := secp256k1pointaffineDecodeAtStarts m profile i here
    exact ⟨width, ast, liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, liftProduct],
      congrArg (Option.map liftProduct) parsed⟩
  | leaf r =>
    cases r with
    | power => exact secp256k1ModPowDecode m i profile inside
    | multiply =>
      obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
        Crypto.Ed25519.ScalarMul.RISCV64.sail_certificate m i profile inside
      exact ⟨width, ast, liftProduct poly, decoded, by simp only [instruction, projected, Option.map_some, liftProduct],
        congrArg (Option.map liftProduct) parsed⟩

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

end Crypto.Secp256k1.PointAffine.RISCV64
