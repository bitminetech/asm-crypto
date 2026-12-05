import Proofs.BlsFp12Frobenius.RISCVSchedule
import Proofs.RISCV64.Generated.SailBlsFpNegDecode
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)

open Crypto.Poly1305.RISCV64 in
abbrev NegateSail {scope : BorrowScope} (env : MemorySchedule scope.protected) :=
  OpSchedule polyInstruction Crypto.Poly1305.RISCV64.Op.width Crypto.Poly1305.RISCV64.Op.step Crypto.Poly1305.RISCV64.Op.accesses env

inductive SailPath {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → Machine → CPU → List (List Observation) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath env tick m s [] m s
  | wrapper {tick : Nat} {m n k : Machine} {s mid out : CPU} {first last : List (List Observation)}
      (head : SailRun env tick m s first n mid) (tail : SailPath env (tick + first.length) n mid last k out) :
      SailPath env tick m s (first ++ last) k out
  | negate {tick : Nat} {m n k : Machine} {s mid out : CPU} {first : List (List Access)}
      {last : List (List Observation)} (head : NegateSail env tick m s first n mid)
      (tail : SailPath env (tick + first.length) n mid last k out) : SailPath env tick m s (nativeEvents first ++ last) k out
  | multiply {tick : Nat} {m n k : Machine} {s mid out : CPU} {first : List (List Access)}
      {last : List (List Observation)} (head : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s first n mid)
      (tail : SailPath env (tick + first.length) n mid last k out) : SailPath env tick m s (nativeEvents first ++ last) k out

structure SailPlacement (base : Addr) (scope : BorrowScope) where
  images : ∀ im : Image, RAMWindow (im.base base) (im.region base).bytes
  ram : ∀ p, scope.protected p → RAMWindow p 1

private theorem negate_decode (m : Machine) (i : Nat) (profile : DecodeProfile m)
    (inside : i < BlsFpNeg.riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk BlsFpNeg.riscvInstructions m i := by
  apply blsFpNegDecode m profile
  have all : blsFpNegStarts = List.range BlsFpNeg.riscvInstructions.length := by decide +kernel
  rw [all]
  exact List.mem_range.mpr inside

private theorem negate_packed (chunk : Array UInt8) (inside : chunk ∈ BlsFpNeg.riscvInstructions) : ChunkPacked chunk := by
  have checked : BlsFpNeg.riscvInstructions.all (fun c =>
    (c.size == (if ((c[1]!.toBitVec).append c[0]!.toBitVec).setWidth 2 = 3#2 then 4 else 2))) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp checked chunk inside)

private theorem unpackRights {scope : BorrowScope} {events : List (List Access)}
    (proof : ∀ e ∈ nativeEvents events, ∀ a ∈ e, CallAccess scope a.event) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) :=
  fun e he a ha => proof _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem ha)

private theorem chunks_held {base : Addr} (c : Invocation base) (img : Image) (j : Nat)
    (fit : j < byteLength img.bytes) :
    (parameters base c.cpu).protected (img.base base + BitVec.ofNat 64 j) :=
  code_held c img j (by change _ < _ + 2; omega)

theorem scheduled_code {base : Addr} (c : Invocation base) (img : Image)
    (env : MemorySchedule (parameters base c.cpu).protected)
    {s : CPU} (loaded : Images base s.mem) (placed : SailPlacement base (parameters base c.cpu))
    (packed : ∀ chunk ∈ img.bytes, ChunkPacked chunk) :
    ScheduledCode env img.bytes (img.base base) s := by
  refine ⟨loaded.loaded img, ⟨placed.images img, loaded.execute img, packed⟩, chunks_held c img, ?_⟩
  intro tick state old
  have same (j : Nat) (fit : j < byteLength img.bytes + 2) := env.preserves tick state _ (code_held c img j fit)
  exact (canExec_cells_eq _ _ _ _ same).symm.trans old

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem ScheduledPath.to_sail {base : Addr} (c : Invocation base)
    {env : MemorySchedule (parameters base c.cpu).protected}
    {tick : Nat} {s out : CPU} {events : List (List Observation)} (run : ScheduledPath base env tick s events out)
    (placed : SailPlacement base (parameters base c.cpu))
    (rights : ∀ e ∈ events, ∀ o ∈ e, CallAccess (parameters base c.cpu) o.event)
    {m : Machine} (board : ScalarBoard m) (image : StateAgrees m s) :
    ∃ final, SailPath env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction run generalizing m with
  | nil => exact ⟨m, .nil _ _ _, image, fun _ _ => rfl⟩
  | @wrapper tick s mid out first last images head tail ih =>
    have facts := scheduled_code c .wrapper env images placed verified_wrapper.packed
    obtain ⟨next, firstRun, nextImage, keep⟩ := head.to_sail verified_wrapper facts placed.ram
      (fun e he => rights e (List.mem_append_left _ he)) board image
    obtain ⟨final, rest, finalImage, finalKeep⟩ :=
      ih (fun e he => rights e (List.mem_append_right _ he)) (board.of_system keep) nextImage
    exact ⟨final, .wrapper firstRun rest, finalImage, keep.trans finalKeep⟩
  | @negate tick s mid out first last images head tail ih =>
    have facts := scheduled_code c .negate env images placed negate_packed
    have childRights := unpackRights (fun e he => rights e (List.mem_append_left _ he))
    have native := head.placement facts.image facts.place facts.held facts.executable
      (fun e he a ha => data_window_of_scope (childRights e he a ha) placed.ram)
    have valid : (BlsFpNeg.riscvInstructions.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true :=
      by decide +kernel
    obtain ⟨next, firstRun, nextImage, keep⟩ := head.to_sail native valid negate_decode board image
    obtain ⟨final, rest, finalImage, finalKeep⟩ :=
      ih (fun e he => rights e (List.mem_append_right _ he)) (board.of_system keep) nextImage
    exact ⟨final, .negate firstRun rest, finalImage, keep.trans finalKeep⟩
  | @multiply tick start s mid out first last target head tail ih =>
    have same (j : BlsFp2Mul.RISCV64.Image) : j.addr start = (Image.multiply j).base base := by
      cases j <;> simp only [BlsFp2Mul.RISCV64.Image.addr, Image.base, target]
    have placement : BlsFp2Mul.RISCV64.SailPlacement start (parameters base c.cpu) := by
      refine ⟨⟨?_⟩, ?_, placed.ram⟩
      · intro j n fit
        rw [same]
        exact code_held c (.multiply j) n fit
      · intro j
        rw [same]
        exact placed.images (.multiply j)
    have childRights := unpackRights (fun e he => rights e (List.mem_append_left _ he))
    obtain ⟨next, firstRun, nextImage, keep⟩ := head.to_sail placement childRights board image
    obtain ⟨final, rest, finalImage, finalKeep⟩ :=
      ih (fun e he => rights e (List.mem_append_right _ he)) (board.of_system keep) nextImage
    exact ⟨final, .multiply firstRun rest, finalImage, keep.trans finalKeep⟩

end Crypto.BlsFp12Frobenius.RISCV64
