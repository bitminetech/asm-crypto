import Proofs.KzgRootsOfUnity.RISCVSail
import Proofs.KzgRootsOfUnity.RISCVLinked
import Proofs.KzgFrInverse.RISCVSail
import Proofs.KzgFrFromU64.RISCVSail
import Proofs.KzgFrMul.RISCVSail
import Proofs.RISCV64.SailOpSchedule
import Proofs.RISCV64.SailChunkFetch
import Proofs.Poly1305.RISCV64SailReplay

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.Keccak256 (byteLength DecodedBytes)
open Crypto.HMACSHA256.RISCV64 (within_scope)

set_option maxRecDepth 65536

def codeBytes (base p : Addr) : Prop :=
  ∃ (r : Routine) (j : Nat), j < byteLength r.bytes + 2 ∧ p = r.address base + BitVec.ofNat 64 j

private theorem fetch_access (op : Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | shiftLeft => simp [Op.accesses, Op.width]
  | core inner =>
    cases inner with
    | shiftRight => simp [Op.accesses, Op.width, Crypto.X25519.Invert.RISCV64.Op.accesses,
        Crypto.X25519.Invert.RISCV64.Op.width]
    | core op =>
      cases op with
      | core poly => exact Crypto.Poly1305.RISCV64.sail_head_fetch poly s
      | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative =>
        simp [Op.accesses, Op.width, Crypto.X25519.Invert.RISCV64.Op.accesses,
          Crypto.X25519.Invert.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
          Crypto.AES128CTR.RISCV64.Op.width]

private theorem valid_site {r : Routine} {bytes : Array UInt8} {op : Op}
    (member : bytes ∈ r.bytes) (parsed : r.decodeChunk bytes = some op) : valid op = true := by
  have all : (r.bytes.all fun chunk => (r.decodeChunk chunk).any valid) = true := by
    cases r <;> decide +kernel
  simpa [parsed] using List.all_eq_true.mp all bytes member

private theorem project_core {width : Nat} {ast : LeanRV64D.instruction} {op : Crypto.X25519.Invert.RISCV64.Op}
    (known : Crypto.X25519.Invert.RISCV64.instruction (width, ast) = some op) :
    projection (width, ast) = some (.core op) := by
  unfold projection
  split
  · rename_i count source destination shape
    change ast = .RTYPE (count, source, destination, .SLL) at shape
    rw [shape] at known
    change (none : Option Crypto.X25519.Invert.RISCV64.Op) = some op at known
    contradiction
  · rw [known]
    rfl

private theorem project_poly {width : Nat} {ast : LeanRV64D.instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (known : polyInstruction (width, ast) = some op) :
    projection (width, ast) = some (embedScalar op) := by
  apply project_core
  rw [Crypto.X25519.Invert.RISCV64.instruction, known]

open Crypto.Kzg.FrInverse.RISCV64 (linkedInstructions)

set_option maxHeartbeats 10000000 in
private theorem mul_decoder_agreement :
    (Routine.multiply.bytes.all fun b =>
      decide (Crypto.Kzg.FrInverse.RISCV64.decodeChunk b =
        (Crypto.Poly1305.RISCV64.decodeChunk b).map
          (fun op => Crypto.X25519.Invert.RISCV64.Op.core (.core op)))) = true := by
  decide +kernel

private theorem linked_decode (m : Machine) (r : Routine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < r.bytes.length) : ChunkImageDecodeAt projection r.decodeChunk r.bytes m i := by
  cases r with
  | roots => exact sail_certificate m i profile inside
  | generator =>
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
      Crypto.Kzg.FrFromU64.RISCV64.sail_certificate m i profile inside
    exact ⟨width, ast, embedScalar poly, decoded, project_poly projected,
      by simp only [Routine.decodeChunk, Routine.bytes, parsed, Option.map_some]⟩
  | inverse =>
    have idx : i < linkedInstructions.length := by
      unfold linkedInstructions
      simp only [List.length_append]
      exact Nat.lt_of_lt_of_le inside (Nat.le_add_right _ _)
    have cert := Crypto.Kzg.FrInverse.RISCV64.sail_certificate m i profile idx
    have chunk : linkedInstructions[i]! = Routine.inverse.bytes[i]! := by
      rw [getElem!_pos linkedInstructions i idx, getElem!_pos Routine.inverse.bytes i inside]
      exact List.getElem_append_left inside
    unfold ChunkImageDecodeAt at cert
    rw [chunk] at cert
    obtain ⟨width, ast, op, decoded, projected, parsed⟩ := cert
    exact ⟨width, ast, .core op, decoded, project_core projected,
      by simp only [Routine.decodeChunk, parsed, Option.map_some]⟩
  | power =>
    let index := Routine.inverse.bytes.length + i
    have idx : index < linkedInstructions.length := by
      change Routine.inverse.bytes.length + i < (Routine.inverse.bytes ++ Routine.power.bytes).length
      simp only [List.length_append]
      omega
    have cert := Crypto.Kzg.FrInverse.RISCV64.sail_certificate m index profile idx
    have chunk : linkedInstructions[index]! = Routine.power.bytes[i]! := by
      rw [getElem!_pos linkedInstructions index idx, getElem!_pos Routine.power.bytes i inside]
      change (Routine.inverse.bytes ++ Routine.power.bytes)[index]'idx = _
      rw [List.getElem_append_right (show Routine.inverse.bytes.length ≤ index by exact Nat.le_add_right _ _)]
      simp [index]
    unfold ChunkImageDecodeAt at cert
    rw [chunk] at cert
    obtain ⟨width, ast, op, decoded, projected, parsed⟩ := cert
    exact ⟨width, ast, .core op, decoded, project_core projected,
      by simp only [Routine.decodeChunk, parsed, Option.map_some]⟩
  | multiply =>
    obtain ⟨width, ast, poly, decoded, projected, parsed⟩ :=
      Crypto.Kzg.FrMul.RISCV64.sail_certificate m i profile inside
    have member : Routine.multiply.bytes[i]! ∈ Routine.multiply.bytes := by
      rw [getElem!_pos Routine.multiply.bytes i inside]
      exact List.getElem_mem inside
    have accepted := of_decide_eq_true (List.all_eq_true.mp mul_decoder_agreement _ member)
    rw [show Crypto.Poly1305.RISCV64.decodeChunk Routine.multiply.bytes[i]! = some poly from parsed] at accepted
    exact ⟨width, ast, embedScalar poly, decoded, project_poly projected,
      by simp only [Routine.decodeChunk, accepted, Option.map_some, embedScalar]⟩

abbrev SailRun {P : Addr → Prop} (env : MemorySchedule P) :=
  OpSchedule projection Op.width Op.step Op.accesses env

theorem scheduled_transfer_preserves_system {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : LinkedSchedule base env tick s events out) (code : LinkedCodeLoaded base s.mem)
    (place : ∀ r : Routine, ChunkCodePlacement r.bytes (r.address base) s.mem)
    (held : ∀ p, codeBytes base p → scope.protected p)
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
    have cells (rt : Routine) (j : Nat) (hj : j < byteLength rt.bytes + 2) :=
      env.preserves tick s _ (held _ ⟨rt,j,hj,rfl⟩)
    have code' : LinkedCodeLoaded base c.mem := by
      refine ⟨?_,?_⟩
      · intro rt j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ (cells rt j (by omega)).symm)).trans
          (code.bytes rt j hj)
      · intro rt j hj
        have same := cells rt j (by omega)
        change s.mem.cells _ = c.mem.cells _ at same
        simpa only [Arm64.Memory.perm, ← same] using code.readOnly rt j hj
    have placed (rt : Routine) : ChunkCodePlacement rt.bytes (rt.address base) c.mem :=
      ⟨(place rt).window,(Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ (cells rt)).symm.trans
        (place rt).executable,(place rt).packed⟩
    let off := (c.pc - r.address base).toNat
    have position : c.pc = r.address base + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected,parsed,_⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((r.fetch_loaded code' position (c.pc-r.address base).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := r.decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have legal := valid_site member site.decoded
    have even : c.pc.toNat % 2 = 0 := beq_iff_eq.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp grants _ (fetch_access op c))).1
    obtain ⟨packed,fetchPlace⟩ := (placed r).site_fetch site position even
    have certHere := linked_decode resumed r _ rb.decode (DecodedBytes.live_chunk site (code'.bytes r)).1
    obtain ⟨ast,dec,proj⟩ := certified_packed_chunk_fetched site (code'.bytes r) position packed certHere
    have memory : OperandMemory c (op.accesses c) := by
      refine ⟨grants,?_⟩
      intro a h kind
      have inside := within_scope (rights _ List.mem_cons_self _ h)
      cases a with
      | fetch => cases kind
      | read | write => exact RAMWindow.of_bytes (fun j hj => data _ (inside j hj))
    obtain ⟨next,retired,nextView,stable⟩ := operands_retire rb rv even legal memory proj
    have step := stepScalar_of_fetch (rb.fetch rv.regs.pc rv.ram fetchPlace) dec rb.compressed retired
    have nextPlace (rt : Routine) : ChunkCodePlacement rt.bytes (rt.address base) (op.step c).mem := by
      refine ⟨(place rt).window,?_,(place rt).packed⟩
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro j hj
      rw [op.permissions]
      exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (placed rt).executable j hj
    obtain ⟨final,run,agree,system⟩ := ih (code'.after_step grants) nextPlace
      (fun e h => rights e (List.mem_cons_of_mem _ h)) (rb.of_system stable) nextView
    have resumedRegisters : SystemRegistersAgree m resumed := fun _ _ => rfl
    exact ⟨final, .cons dec proj step run, agree, resumedRegisters.trans (stable.trans system)⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
