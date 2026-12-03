import Proofs.RISCV64.SailBorrowPlacement
import Proofs.RISCV64.SailOperandProof
import Proofs.ChaCha20.RISCV64SailBlockReplay
import Proofs.ChaCha20.RISCV64BlockScheduling
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode
import Proofs.RISCV64.SailOpSchedule

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (fetchBytes)
open Crypto.ARM64.Imported (address_reconstruct)
open LeanRV64D

set_option maxRecDepth 12000

/-- Board layout and operand legality in the RAM snapshots supplied by the
    memory schedule. Each snapshot precedes its corresponding instruction. -/
noncomputable def SailScheduleFacts (base : Addr)
    {P : Addr → Prop} (env : MemorySchedule P) : Nat → CPU → List Op → Prop
  | _, _, [] => True
  | tick, s, op :: tail =>
    let live := s.write (env.advance tick s)
    loaded base live ∧ ChunkCodePlacement blockInstructions base live.mem ∧
    (∀ a ∈ op.accesses live, a.isData = true → RAMWindow a.span.1 a.span.2) ∧
    SailScheduleFacts base env (tick + 1) (op.step live) tail

theorem ScheduledBlockExecution.to_sail {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {code : List Op} {events : List (List Access)}
    (path : ScheduledBlockExecution base env tick s code events out)
    (facts : SailScheduleFacts base env tick s code)
    (valid : (blockInstructions.all fun bytes => (decodeChunk bytes).any validChaCha) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < blockInstructions.length →
      ChunkImageDecodeAt chachaInstruction decodeChunk blockInstructions m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule chachaInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  induction path generalizing m with
  | nil tick s => exact ⟨m, .nil tick m s, view, fun _ _ => rfl⟩
  | @step tick s out op tail events fetched granted rest ih =>
    let live := s.write (env.advance tick s)
    let resumed := resumeRAM m (env.advance tick s)
    have related : StateAgrees resumed live := resumeRAM_registers m s (env.advance tick s) view.regs
    have sys : SystemRegistersAgree m resumed := fun _ _ => rfl
    have platform := board.of_system sys
    obtain ⟨image, place, operands, later⟩ := facts
    let off := (live.pc - base).toNat
    have pc : live.pc = base + BitVec.ofNat 64 off := (address_reconstruct base live.pc).symm
    have bound : off < 2^64 := (live.pc - base).isLt
    have parsed : decodeAt off = some op := by
      cases h : decodeAt off with
      | none =>
        change (decodeAt off).bind (fun expected =>
          decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (live.mem.read8 a))
            live.pc expected.width)) = some op at fetched
        rw [h] at fetched
        cases fetched
      | some prior =>
        have old := fetch_loaded image pc bound h
        change fetch base live = some op at fetched
        rw [fetched] at old
        rw [← Option.some.inj old]
    obtain ⟨site⟩ := sail_block_site parsed
    have grant := List.all_eq_true.mp granted _ (sail_fetch_member op live)
    have even : live.pc.toNat % 2 = 0 := by
      change (Access.fetch live.pc op.width).permitted live.mem = true at grant
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at grant
      exact grant.1
    obtain ⟨packed, fetchPlace⟩ := place.site_fetch site pc even
    obtain ⟨ast, decoded, projected⟩ :=
      certified_packed_chunk_fetched site image pc packed (certificate resumed site.before.length
        platform.decode (DecodedBytes.live_chunk site image).1)
    have listed : site.bytes ∈ blockInstructions := by
      exact (congrArg (fun xs => site.bytes ∈ xs) site.partition).mpr (by simp)
    have legal : validChaCha op = true := by
      simpa [site.decoded] using List.all_eq_true.mp valid site.bytes listed
    have checked := chachaOperand_retire platform related even legal ⟨granted, operands⟩ projected
    obtain ⟨after, retired, next, stable⟩ := checked
    have head := stepScalar_of_fetch
      (platform.fetch related.regs.pc related.ram fetchPlace) decoded platform.compressed retired
    obtain ⟨actual, run, final, system⟩ :=
      ih later (platform.of_system stable) next
    exact ⟨actual, .cons decoded projected head run, final, sys.trans (stable.trans system)⟩

/-- All paths for the same instruction list and memory environment have the
    same events. This lets the Sail transfer reuse the caller's borrow proof. -/
theorem ScheduledBlockExecution.events_eq {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s x y : CPU}
    {code : List Op} {front back : List (List Access)}
    (first : ScheduledBlockExecution base env tick s code front x)
    (second : ScheduledBlockExecution base env tick s code back y) : front = back := by
  induction first generalizing y back with
  | nil => cases second; rfl
  | step _ _ _ ih =>
    cases second with
    | step _ _ tail => rw [ih tail]

theorem ScheduledBlockExecution.placement {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {code : List Op} {events : List (List Access)}
    (path : ScheduledBlockExecution base env tick s code events out)
    (image : loaded base s) (place : ChunkCodePlacement blockInstructions base s.mem)
    (held : ∀ j < Crypto.Keccak256.byteLength blockInstructions, P (base + BitVec.ofNat 64 j))
    (exec : ∀ tick cpu, cpu.mem.canExec base (Crypto.Keccak256.byteLength blockInstructions + 2) = true →
      (env.advance tick cpu).canExec base (Crypto.Keccak256.byteLength blockInstructions + 2) = true)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) :
    SailScheduleFacts base env tick s code := by
  induction path with
  | nil => trivial
  | @step tick s out op tail events fetched granted rest ih =>
    let live := s.write (env.advance tick s)
    have liveImage : loaded base live := by
      intro j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
        (env.preserves tick s _ (held j hj)).symm)).trans (image j hj)
    have livePlace : ChunkCodePlacement blockInstructions base live.mem :=
      ⟨place.window, exec tick s place.executable, place.packed⟩
    have nextPlace : ChunkCodePlacement blockInstructions base (op.step live).mem := by
      have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.perm live)
        (·.x) base (Crypto.Keccak256.byteLength blockInstructions + 2)
      exact ⟨place.window, by simpa only [Arm64.Memory.canExec, keep] using livePlace.executable,
        place.packed⟩
    have nextImage : loaded base (op.step live) := by
      intro j hj
      have executable := (Crypto.ARM64.Imported.allPerm_true_iff live.mem (·.x) _ _).mp
        livePlace.executable j (by omega)
      have cell := op.protected live (base + BitVec.ofNat 64 j) granted (by simp [executable])
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ cell)).trans (liveImage j hj)
    exact ⟨liveImage, livePlace, data _ List.mem_cons_self,
      ih nextImage nextPlace (fun e h => data e (List.mem_cons_of_mem _ h))⟩


end Crypto.ChaCha20.RISCV64
