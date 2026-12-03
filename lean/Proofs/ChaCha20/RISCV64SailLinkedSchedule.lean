import Proofs.RISCV64.SailBorrowPlacement
import Proofs.RISCV64.SailOperandProof
import Proofs.ChaCha20.RISCV64SailLinked
import Proofs.ChaCha20.RISCV64LinkedScheduling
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
noncomputable def SailLinkedScheduleFacts (base : Addr)
    {P : Addr → Prop} (env : MemorySchedule P) : Nat → CPU → List Op → Prop
  | _, _, [] => True
  | tick, s, op :: tail =>
    let live := s.write (env.advance tick s)
    loadedLinked base live ∧ SailLinkedPlacement base live.mem ∧
    (∀ a ∈ op.accesses live, a.isData = true → RAMWindow a.span.1 a.span.2) ∧
    SailLinkedScheduleFacts base env (tick + 1) (op.step live) tail

theorem ScheduledLinkedExecution.to_sail {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {code : List Op} {events : List (List Access)}
    (path : ScheduledLinkedExecution base env tick s code events out)
    (facts : SailLinkedScheduleFacts base env tick s code)
    (valid : ((blockInstructions ++ xorInstructions).all
      fun bytes => (decodeChunk bytes).any validChaCha) = true)
    (blockCert : ∀ (m : Machine) n, DecodeProfile m → n < blockInstructions.length →
      ChunkImageDecodeAt chachaInstruction decodeChunk blockInstructions m n)
    (xorCert : ∀ (m : Machine) n, DecodeProfile m → n < xorInstructions.length →
      ChunkImageDecodeAt chachaInstruction decodeChunk xorInstructions m n)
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
    have grant := List.all_eq_true.mp granted _ (sail_fetch_member op live)
    have even : live.pc.toNat % 2 = 0 := by
      change (Access.fetch live.pc op.width).permitted live.mem = true at grant
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at grant
      exact grant.1
    obtain ⟨ast, decoded, projected, fetchPlace, chunk, listed, parsed⟩ :=
      linked_ast platform image place fetched even blockCert xorCert
    have legal : validChaCha op = true := by
      simpa [parsed] using List.all_eq_true.mp valid chunk listed
    have checked := chachaOperand_retire platform related even legal ⟨granted, operands⟩ projected
    obtain ⟨after, retired, next, stable⟩ := checked
    have head := stepScalar_of_fetch
      (platform.fetch related.regs.pc related.ram fetchPlace) decoded platform.compressed retired
    obtain ⟨actual, run, final, system⟩ :=
      ih later (platform.of_system stable) next
    exact ⟨actual, .cons decoded projected head run, final, sys.trans (stable.trans system)⟩

theorem ScheduledLinkedExecution.events_eq {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s x y : CPU}
    {code : List Op} {front back : List (List Access)}
    (first : ScheduledLinkedExecution base env tick s code front x)
    (second : ScheduledLinkedExecution base env tick s code back y) : front = back := by
  induction first generalizing y back with
  | nil => cases second; rfl
  | step _ _ _ ih =>
    cases second with
    | step _ _ tail => rw [ih tail]

theorem ScheduledLinkedExecution.placement {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {code : List Op} {events : List (List Access)}
    (path : ScheduledLinkedExecution base env tick s code events out)
    (image : loadedLinked base s) (place : SailLinkedPlacement base s.mem)
    (heldBlock : ∀ j < Crypto.Keccak256.byteLength blockInstructions, P (atByte base j))
    (heldXor : ∀ j < Crypto.Keccak256.byteLength xorInstructions, P (atByte (atByte base xorOffset) j))
    (exec : ∀ tick cpu address n, cpu.mem.canExec address n = true →
      (address, n) ∈ [(base, Crypto.Keccak256.byteLength blockInstructions + 2),
        (atByte base xorOffset, Crypto.Keccak256.byteLength xorInstructions + 2)] →
      (env.advance tick cpu).canExec address n = true)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) :
    SailLinkedScheduleFacts base env tick s code := by
  induction path with
  | nil => trivial
  | @step tick s out op tail events fetched granted rest ih =>
    let live := s.write (env.advance tick s)
    have liveImage : loadedLinked base live := by
      constructor
      · intro j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
          (env.preserves tick s _ (heldBlock j hj)).symm)).trans (image.1 j hj)
      · intro j hj
        exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
          (env.preserves tick s _ (heldXor j hj)).symm)).trans (image.2 j hj)
    have livePlace : SailLinkedPlacement base live.mem :=
      ⟨⟨place.block.window, exec tick s _ _ place.block.executable (by simp), place.block.packed⟩,
       ⟨place.xor.window, exec tick s _ _ place.xor.executable (by simp), place.xor.packed⟩⟩
    obtain ⟨nextPlace, nextImage⟩ := livePlace.keep liveImage op granted
    exact ⟨liveImage, livePlace, data _ List.mem_cons_self,
      ih nextImage nextPlace (fun e h => data e (List.mem_cons_of_mem _ h))⟩

end Crypto.ChaCha20.RISCV64
