import Proofs.KzgChallenge.RISCVPrepare

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.Poly1305.RISCV64 (Op Replay execute CodeGrants loaded DataGrants observations)

theorem replay_readable {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {trace : List (List Access)} (path : Replay bytes base s ops trace t)
    (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step _ _ _ ih => exact ih ((Op.memory_grants _ _ p n).2 read)

theorem replay_writable {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {ops : List Op} {trace : List (List Access)} (path : Replay bytes base s ops trace t)
    (p : Addr) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih.trans (Op.memory_grants _ _ p n).1

private theorem plus_aligned (p : Addr) (off : Nat) (pa : p.toNat % 8 = 0) (oa : off % 8 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem copy_grants {image : Image} {base : Addr} (c : Invocation image base)
    {ready : CPU} {ops : List Op} {trace : List (List Access)} (path : Replay image.chunks base c.cpu ops trace ready)
    (source : Region) (member : source ∈ sharedRegions image base c.cpu)
    (sizeWords offset : Nat) (size : source.bytes = 8 * sizeWords) (fits : offset + 8 * sizeWords ≤ 131232)
    (sourceAlign : source.base.toNat % 8 = 0) (offsetAlign : offset % 8 = 0)
    (src : ready.reg 14#5 = source.base)
    (dst : ready.reg 13#5 = (workRegion c.cpu).base + BitVec.ofNat 64 offset) :
    CopyGrants ready sizeWords := by
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have work := c.valid _ (List.mem_append_right _ w)
  have sv := c.valid source (List.mem_append_left _ member)
  let target := regionSlice (workRegion c.cpu) offset (8 * sizeWords)
  have tv : target.Valid := regionSlice_valid _ _ _ work (by change _ ≤ 131232; exact fits)
  refine ⟨?_, src ▸ sourceAlign, dst ▸ plus_aligned _ _ (c.aligned _ (by simp)) offsetAlign, ?_, ?_⟩
  · intro i within
    rw [src, dst]
    let p := source.base + BitVec.ofNat 64 i
    have inSource := caller_region_contains_offset source sv i (by rw [size]; exact within)
    have noTarget : ¬target.Contains p := fun hit =>
      c.borrow _ w source member p ⟨regionSlice_inside _ _ _ work (by change _ ≤ 131232; exact fits) p hit, inSource⟩
    exact caller_outside_delta target tv p noTarget
  · intro i within
    rw [src]
    exact replay_readable path _ _ (caller_region_read _ _ sv
      (fun p hit => c.readable p (.inl ⟨_, member, hit⟩)) _ _ (by rw [size]; omega))
  · intro i within
    rw [dst, replay_writable path, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_write _ _ work (fun p hit => c.writable _ ⟨_, w, hit⟩) _ _ (by change _ ≤ 131232; omega)

structure WorkspacePath {image : Image} {base : Addr} (c : Invocation image base) (out : CPU)
    (ops : List Op) (events : List (List Access)) : Prop where
  path : Replay image.chunks base c.cpu ops events out
  length : events.length = 98381
  shape : ∃ head b,
    head = observations (fragmentOps image .entry) c.cpu ∧
    CopyGrants (blobStart base c.cpu) 16384 ∧ CopyGrants (readyCommitment b) 6 ∧
    CopyPrefix (blobStart base c.cpu) b 16384 16384 ∧ b.pc = base + 128#64 ∧
    events = ((head ++ copyHistory (blobStart base c.cpu) 16384) ++
      observations (fragmentOps image .toCommitment) b) ++ copyHistory (readyCommitment b) 6
  encoded : EncodedByteList out.mem (c.cpu.reg 13#5) (message c.blob c.commitment)
  pc : out.pc = base + 150#64
  stack : out.reg 2#5 = c.cpu.reg 2#5 - 112#64
  result : out.reg 9#5 = c.cpu.reg 10#5
  work : out.reg 20#5 = c.cpu.reg 13#5
  frame : ∀ p, ¬(workRegion c.cpu).Contains p → out.mem.cells p = (framed c.cpu).mem.cells p

private theorem preserve_copy (r : Crypto.RISCV64.Reg) {base : Addr} {s b q : CPU}
    (blob : CopyPrefix (blobStart base s) b 16384 16384) (commit : CopyPrefix (readyCommitment b) q 6 6)
    (r₁ : r ≠ 5#5) (r₂ : r ≠ 13#5) (r₃ : r ≠ 14#5) (r₄ : r ≠ 15#5) :
    q.reg r = (blobStart base s).reg r := by
  rw [commit.preserved r r₁ r₂ r₃ r₄]
  have mid : (readyCommitment b).reg r = b.reg r := by
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp [readyCommitment, Crypto.RISCV64.reg_put, r₃, r₄, zero]

  rw [mid]
  exact blob.preserved r r₁ r₂ r₃ r₄

attribute [local irreducible] copyHistory

set_option maxHeartbeats 5000000 in
theorem runs_workspace {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ out ops events, WorkspacePath c out ops events := by
  obtain ⟨head, front, frontCount⟩ := wrapper_enters_blob c
  let start := blobStart base c.cpu
  have regs := blob_regs base c.cpu
  have atBlob : start.pc = base + BitVec.ofNat 64 (CopySite.blob.offset) := by
    rw [blob_pc, c.pc]
    rfl
  have bm : blobRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have bAlign := c.aligned (blobRegion c.cpu) (by simp)
  have bGrants := copy_grants c front _ bm 16384 56 rfl (by decide) bAlign (by decide) regs.1 regs.2.1
  obtain ⟨code, text⟩ := front.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨blobOps, blobTrace, copied, blobCount, blobHistory⟩ := copy_loop_fetched image base .blob start 16384 16384
    (by decide) (by decide) (by decide) regs.2.2.1 bGrants atBlob code text
  let b := copies start 16384
  have blob := copy_prefix start 16384 16384 (by decide) (by decide) (by decide) regs.2.2.1 bGrants.separated
  have atCommitArgs : b.pc = base + 128#64 := by
    rw [blob.pc, if_pos rfl, atBlob, BitVec.add_assoc]
    rfl
  have pre := front.append copied
  obtain ⟨codeNext, textNext⟩ := pre.keeps_code c.wrapper c.wrapper_grants
  have argsGrant : DataGrants (fragmentOps image .toCommitment) b := by
    rw [exact_commitment_args]
    exact ⟨rfl, rfl, trivial⟩
  obtain ⟨setup, setupRun⟩ := fetched_fragment image base .toCommitment b atCommitArgs codeNext textNext argsGrant
  have effect : execute (fragmentOps image .toCommitment) b = readyCommitment b := by
    rw [exact_commitment_args, commitment_argument_effect]
  rw [effect] at setupRun
  have setupCount : setup.length = 2 := by rw [setupRun.event_count, exact_commitment_args]; rfl
  have further := pre.append setupRun
  have ready := commitment_cursor blob
  let p := readyCommitment b
  have atCommitment : p.pc = base + BitVec.ofNat 64 (CopySite.commitment.offset) := by
    change b.pc + 6#64 = _
    rw [atCommitArgs, BitVec.add_assoc]
    rfl
  have cm : commitmentRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have cAlign := c.aligned (commitmentRegion c.cpu) (by simp)
  have cGrants := copy_grants c further _ cm 6 131128 rfl (by decide) cAlign (by decide) ready.1 ready.2.1
  obtain ⟨codeLast, textLast⟩ := further.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨commitOps, commitTrace, committed, commitCount, commitHistory⟩ := copy_loop_fetched image base .commitment p 6 6
    (by decide) (by decide) (by decide) ready.2.2 cGrants atCommitment codeLast textLast
  have commit := copy_prefix p 6 6 (by decide) (by decide) (by decide) ready.2.2 cGrants.separated
  refine ⟨_, _, _, further.append committed, ?_, ?_, workspace_encoded c blob commit, ?_, ?_, ?_, ?_, copied_workspace_frame c blob commit⟩
  · simp only [List.length_append, frontCount, blobCount, setupCount, commitCount]
  · refine ⟨head, b, front.observations_eq, bGrants, cGrants, blob, atCommitArgs, ?_⟩
    rw [blobHistory, setupRun.observations_eq, commitHistory]
  · rw [commit.pc, if_pos rfl, atCommitment, BitVec.add_assoc]
    rfl
  · exact (preserve_copy _ blob commit (by decide) (by decide) (by decide) (by decide)).trans (blob_stack base c.cpu)
  · exact (preserve_copy _ blob commit (by decide) (by decide) (by decide) (by decide)).trans regs.2.2.2.1
  · exact (preserve_copy _ blob commit (by decide) (by decide) (by decide) (by decide)).trans regs.2.2.2.2.2

end Crypto.Kzg.Challenge.RISCV64
