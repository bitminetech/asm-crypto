import Proofs.KzgCellChallenge.X86CommitData
import Proofs.KzgCellChallenge.X86CopyTrace
import Proofs.KzgCellChallenge.HashCall

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (copySteps copyEvents)

structure CommitmentLoop {image : Image} {base : Val} (c : Invocation image base) (i : Nat)
    (s : Cpu) : Prop where
  view : View c s.mem
  pc : s.rip = base + 153#64
  live : s.ms = none
  direction : s.flags.df = false
  index : s.regs.get .r15 = BitVec.ofNat 64 i
  limit : s.regs.get .r13 = BitVec.ofNat 64 c.args.commitments.size
  records : s.regs.get .r14 = BitVec.ofNat 64 c.args.entries.size
  dest : s.regs.get .rdi = commitmentDest c i
  request : s.regs.get .rbp = c.request.base
  result : s.regs.get .rbx = c.cpu.regs.get .rdi
  work : s.regs.get .r12 = c.cpu.regs.get .rdx
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  rows : ∀ j : Fin c.args.commitments.size, j.val < i →
    ByteSpan (byteView s.mem) (commitmentDest c j.val) ⟨c.args.commitments[j].toArray⟩

def commitGuard (s : Cpu) := run Loop.commitments.guard s
def commitAfterCopy (s : Cpu) := copySteps (commitSetup (commitGuard s)) 49
def commitNext (s : Cpu) := run Loop.commitments.tailOps (commitAfterCopy s)

def commitmentEvents (s : Cpu) :=
  let guard := commitGuard s
  let copy := commitSetup guard
  eventsFor Loop.commitments.guard s ++ eventsFor loadCommitment guard ++
    copyEvents copy.rip (copy.regs.get .rsi) (copy.regs.get .rdi) CopySite.commitment.count ++
    eventsFor Loop.commitments.tailOps (commitAfterCopy s)

structure CommitmentEventState {image : Image} {base : Val} (c : Invocation image base) (i : Nat)
    (s : Cpu) : Prop where
  inside : i < c.args.commitments.size
  guardPC : (commitGuard s).rip = base + 158#64
  guardLive : (commitGuard s).ms = none
  table : tableAddress (commitGuard s) 8#64 = c.request.table
  setupPC : (commitSetup (commitGuard s)).rip = base + 171#64
  source : (commitSetup (commitGuard s)).regs.get .rsi = (commitmentSource ⟨i, inside⟩).base
  dest : (commitSetup (commitGuard s)).regs.get .rdi = commitmentDest c i
  tailPC : (commitAfterCopy s).rip = base + 173#64
  tailLive : (commitAfterCopy s).ms = none

inductive CommitmentsTrace {image : Image} {base : Val} (c : Invocation image base) :
    Nat → Nat → Cpu → Cpu → List Event → Prop where
  | nil (i : Nat) (s : Cpu) : CommitmentsTrace c i 0 s s []
  | snoc {i n : Nat} {s mid : Cpu} {head : List Event} :
    CommitmentsTrace c i n s mid head → CommitmentLoop c (i + n) mid →
    CommitmentEventState c (i + n) mid →
    CommitmentsTrace c i (n + 1) s (commitNext mid) (head ++ commitmentEvents mid)

theorem commitment_guard_effect {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    {i : Nat} (loop : CommitmentLoop c i s) (within : i ≤ c.args.commitments.size) :
    let t := commitGuard s
    t.rip = (if i = c.args.commitments.size then base + 179#64 else base + 158#64) ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = false := by
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mFit : c.args.commitments.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  have atExit : s.rip + BitVec.ofNat 64 (Loop.commitments.stop - Loop.commitments.head) = base + 179#64 := by
    rw [loop.pc, BitVec.add_assoc]
    rfl
  have safe : canonical (s.rip + BitVec.ofNat 64 (Loop.commitments.stop - Loop.commitments.head)) = true := by
    rw [atExit]
    exact canonical_text c (off := 179) (by decide)
  have g := guard_effect s .commitments loop.live safe
  refine ⟨?_, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.trans loop.direction⟩
  change (run Loop.commitments.guard s).rip = _
  rw [g.1, atExit]
  simp only [Loop.limit, loop.limit, loop.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mFit,
    Nat.mod_eq_of_lt iFit, loop.pc, BitVec.add_assoc]
  have stop : c.args.commitments.size ≤ i ↔ i = c.args.commitments.size := by omega
  by_cases ended : i = c.args.commitments.size
  · simp [ended, stop]
  · simp [ended, stop]

set_option maxHeartbeats 3000000 in
theorem exact_commitment_path (image : Image) :
    checkSequence image 153 Loop.commitments.guard = true ∧
      checkSequence image 158 loadCommitment = true ∧
      checkSequence image 173 Loop.commitments.tailOps = true := by
  cases image <;> decide +kernel

theorem commitment_latch_ready {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} (pc : s.rip = base + 173#64) (live : s.ms = none) :
    Ready c.authority s Loop.commitments.tailOps := by
  let added : Instr := ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩
  let jumped : Instr := ⟨.jmp (.rel (-26#64)), 2⟩
  have effect := add_imm_q s .r15 1#64 live
  have atJump : (step added s).rip = base + 177#64 := by
    change (step ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩ s).rip = _
    rw [effect, pc, BitVec.add_assoc]
    rfl
  have alive : (step added s).ms = none := congrArg Cpu.ms effect |>.trans live
  change Ready c.authority s [added, jumped]
  apply ready_none c (off := 173) pc (by decide) live rfl
  exact ready_none c (off := 177) atJump (by decide) alive rfl trivial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem run_commitment {image : Image} {base : Val} {c : Invocation image base} {s : Cpu} {i : Nat}
    (loop : CommitmentLoop c i s) (inside : i < c.args.commitments.size)
    (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (commitNext s) ∧
      CommitmentLoop c (i + 1) (commitNext s) ∧ events = commitmentEvents s ∧ CommitmentEventState c i s ∧
      ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (commitmentOffset i) 48).Contains p →
        (commitNext s).mem.read p = s.mem.read p := by
  let j : Fin c.args.commitments.size := ⟨i, inside⟩
  let guard := commitGuard s
  let copy := commitSetup guard
  let after := commitAfterCopy s
  let work := c.args.work (c.cpu.regs.get .rdx)
  let src := commitmentSource j
  have g := commitment_guard_effect loop (by omega)
  have guardPC : guard.rip = base + 158#64 := by rw [show guard.rip = _ from g.1, if_neg (by omega)]
  have view : View c guard.mem := g.2.2.1.symm ▸ loop.view
  have req : guard.regs.get .rbp = c.request.base := (congrArg (fun r => r.get .rbp) g.2.1).trans loop.request
  have index : guard.regs.get .r15 = BitVec.ofNat 64 j.val := (congrArg (fun r => r.get .r15) g.2.1).trans loop.index
  have dst : guard.regs.get .rdi = commitmentDest c i :=
    (congrArg (fun r => r.get .rdi) g.2.1).trans loop.dest
  have prepared := commit_setup_positions view req j index guardPC g.2.2.2.1
  have copyDir : copy.flags.df = false := (congrArg Flags.df prepared.2.2.2.2.1).trans g.2.2.2.2
  have srcPtr : copy.regs.get .rsi = src.base + BitVec.ofNat 64 0 := by
    simpa only [BitVec.add_zero] using prepared.2.2.1
  have dstPtr : copy.regs.get .rdi = work.base + BitVec.ofNat 64 (commitmentOffset i) :=
    (prepared.2.2.2.2.2.2 .rdi (by decide) (by decide)).trans dst
  have srcMem : src ∈ shared c.request (codeRegions image base c.cpu) := commitment_in j
  have workMem : work ∈ exclusive c.args (c.cpu.regs.get .rdi) (c.cpu.regs.get .rdx) (frame c.cpu) := by
    simp [work, exclusive]
  have fits : commitmentOffset i + CopySite.commitment.count ≤ work.bytes := by
    change commitmentOffset i + 48 ≤ workExtent _ _
    unfold commitmentOffset workExtent inputExtent
    omega
  have signed := exact_commitment_path image
  obtain ⟨gs, guardReplay, _, sg⟩ := replay_sequence signed.1 loop.pc c.wrapper_authority code
    (guard_ready c .commitments s loop.pc loop.live)
  obtain ⟨setupEvents, setupReplay, _, ss⟩ :=
    replay_sequence signed.2.1 guardPC c.wrapper_authority (guardReplay.keeps_code c.wrapper_authority code)
      (commitment_ready view req j index guardPC g.2.2.2.1)
  have front := guardReplay.append setupReplay
  obtain ⟨copyReplay, copyResult⟩ := copy_borrowed c copy .commitment (by exact prepared.1)
    (front.keeps_code c.wrapper_authority code) prepared.2.2.2.2.2.1 copyDir prepared.2.1
    srcMem workMem 0 (commitmentOffset i) (by change 48 ≤ 48; decide) fits srcPtr dstPtr
  have afterPC : after.rip = base + 173#64 := by
    rw [show after.rip = copy.rip + 2#64 from copyResult.next, prepared.1, BitVec.add_assoc]
    rfl
  have afterLive : after.ms = none := copyResult.live
  have toHead : after.rip + BitVec.ofInt 64 ((Loop.commitments.head : Int) - Loop.commitments.tailSite) = base + 153#64 := by
    rw [afterPC, BitVec.add_assoc]
    rfl
  have safe : canonical (after.rip + BitVec.ofInt 64 ((Loop.commitments.head : Int) -
      Loop.commitments.tailSite)) = true := by
    rw [toHead]
    exact canonical_text c (off := 153) (by decide)
  have last := back_effect after .commitments afterLive safe
  have forward := front.append copyReplay
  obtain ⟨tailEvents, tailReplay, _, st⟩ := replay_sequence signed.2.2 afterPC c.wrapper_authority
    (forward.keeps_code c.wrapper_authority code) (commitment_latch_ready c afterPC afterLive)
  have written : View c copy.mem := prepared.2.2.2.1.symm ▸ view
  obtain ⟨afterView, newRow, other⟩ := copy_written written copyResult srcMem workMem 0
    (commitmentOffset i) (by change 48 ≤ 48; decide) fits srcPtr dstPtr ⟨c.args.commitments[j].toArray⟩
    (by simp [ByteArray.size, CopySite.count]) (by simpa only [BitVec.add_zero] using commitment_span j)
  have tailRegs : (commitNext s).regs = after.regs.set .r15 (after.regs.get .r15 + 1#64) := last.2.1
  have keep (r : GPR) (counter : r ≠ .r15) (source : r ≠ .rsi) (dest : r ≠ .rdi) (count : r ≠ .rcx) :
      (commitNext s).regs.get r = s.regs.get r := by
    have copied : after.regs.get r = copy.regs.get r := copyResult.other r source dest count
    have before : copy.regs.get r = guard.regs.get r := prepared.2.2.2.2.2.2 _ count source
    rw [tailRegs, Regs.get_set_ne _ _ _ _ (Ne.symm counter), copied, before, g.2.1]
  have outMem : (commitNext s).mem = after.mem := last.2.2.1
  have outside : ∀ p, ¬(regionSlice work (commitmentOffset i) 48).Contains p →
      (commitNext s).mem.read p = s.mem.read p := by
    intro p away
    have preMem : copy.mem = s.mem := prepared.2.2.2.1.trans g.2.2.1
    rw [outMem]
    exact (other p away).trans (congrArg (fun m => m.read p) preMem)
  have shape : gs ++ setupEvents ++
      copyEvents copy.rip (copy.regs.get .rsi) (copy.regs.get .rdi) CopySite.commitment.count ++ tailEvents =
      commitmentEvents s := by
    unfold commitmentEvents
    rw [sg, ss, st]
  have table : tableAddress guard 8#64 = c.request.table := by
    rw [tableAddress, req]
    exact view.requestWord 1
  have signal : CommitmentEventState c i s := ⟨inside, guardPC, g.2.2.2.1, table, prepared.1,
    prepared.2.2.1, dstPtr, afterPC, afterLive⟩
  refine ⟨_, forward.append tailReplay, ⟨outMem.symm ▸ afterView, last.1.trans toHead, last.2.2.2.1,
    last.2.2.2.2.trans ((congrArg Flags.df copyResult.flags).trans copyDir), ?_,
    (keep .r13 (by decide) (by decide) (by decide) (by decide)).trans loop.limit,
    (keep .r14 (by decide) (by decide) (by decide) (by decide)).trans loop.records, ?_,
    (keep .rbp (by decide) (by decide) (by decide) (by decide)).trans loop.request,
    (keep .rbx (by decide) (by decide) (by decide) (by decide)).trans loop.result,
    (keep .r12 (by decide) (by decide) (by decide) (by decide)).trans loop.work,
    (keep .rsp (by decide) (by decide) (by decide) (by decide)).trans loop.stack, ?_⟩, shape, signal, outside⟩
  · have copied : after.regs.get .r15 = copy.regs.get .r15 := copyResult.other _ (by decide) (by decide) (by decide)
    have copiedSetup : copy.regs.get .r15 = guard.regs.get .r15 := prepared.2.2.2.2.2.2 _ (by decide) (by decide)
    rw [tailRegs, Regs.get_set_same, copied, copiedSetup, index, BitVec.ofNat_add]
  · have copied : after.regs.get .rdi = copy.regs.get .rdi + 48#64 := copyResult.destination
    rw [tailRegs, Regs.get_set_ne _ _ _ _ (by decide : (GPR.r15 : GPR) ≠ .rdi),
      copied, dstPtr, commitmentDest, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [outMem]
    intro k earlier
    by_cases latest : k.val = i
    · have same : k = j := Fin.eq_of_val_eq latest
      subst k
      exact newRow
    · have valid := c.geometry.valid work (List.mem_append_right _ workMem)
      have oldRoom : commitmentOffset k.val + 48 ≤ work.bytes := by
        unfold commitmentOffset at *
        change _ ≤ workExtent _ _
        change _ ≤ workExtent _ _ at fits
        change 72 + 48 * i + 48 ≤ workExtent _ _ at fits
        omega
      have apart := regionSlices_disjoint work (commitmentOffset k.val) 48 (commitmentOffset i) 48 valid
        (by unfold commitmentOffset; omega) fits
      intro octet
      have byte : octet.val < 48 := by simpa only [ByteArray.size, Vector.size_toArray] using octet.isLt
      have p := caller_region_contains_offset _ (regionSlice_valid _ _ _ valid oldRoom) octet.val byte
      have stable : after.mem.read (commitmentDest c k.val + BitVec.ofNat 64 octet.val) =
          copy.mem.read (commitmentDest c k.val + BitVec.ofNat 64 octet.val) :=
        other _ (fun hit => apart _ ⟨p, hit⟩)
      have prior := loop.rows k (by omega) octet
      rw [byteView_read] at prior ⊢
      rw [stable, prepared.2.2.2.1, g.2.2.1]
      exact prior

theorem replay_commitments {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    {i : Nat} (loop : CommitmentLoop c i s) (code : loaded (chunks image) base s)
    (rounds : Nat) (within : i + rounds ≤ c.args.commitments.size) :
    ∃ out events, LinkedReplay (family image base) c.authority s events out ∧ CommitmentLoop c (i + rounds) out ∧
      CommitmentsTrace c i rounds s out events ∧
      ∀ p, (∀ j, i ≤ j → j < i + rounds →
        ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (commitmentOffset j) 48).Contains p) →
        out.mem.read p = s.mem.read p := by
  induction rounds with
  | zero => exact ⟨s, [], .nil _, loop, .nil i s, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨mid, first, prior, invariant, previous, keep⟩ := ih (by omega)
    have inside : i + n < c.args.commitments.size := by omega
    obtain ⟨last, next, final, shape, signal, stable⟩ := run_commitment invariant inside (prior.keeps_code c.wrapper_authority code)
    refine ⟨commitNext mid, first ++ last, prior.append next, final, shape.symm ▸ CommitmentsTrace.snoc previous invariant signal, ?_⟩
    intro p avoid
    exact (stable p (avoid (i + n) (by omega) (by omega))).trans
      (keep p (fun j lo hi => avoid j lo (by omega)))

theorem commitment_exit {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (loop : CommitmentLoop c c.args.commitments.size s) (code : loaded (chunks image) base s) :
    ∃ events, LinkedReplay (family image base) c.authority s events (commitGuard s) ∧
      (commitGuard s).rip = base + 179#64 ∧ (commitGuard s).regs = s.regs ∧ (commitGuard s).mem = s.mem ∧
      (commitGuard s).ms = none ∧ (commitGuard s).flags.df = false ∧
      events = eventsFor Loop.commitments.guard s := by
  obtain ⟨events, replay, _, shape⟩ := replay_sequence (exact_commitment_path image).1 loop.pc c.wrapper_authority code
    (guard_ready c .commitments s loop.pc loop.live)
  obtain ⟨pc, regs, mem, live, df⟩ := commitment_guard_effect loop (Nat.le_refl _)
  exact ⟨events, replay, by simpa only [if_pos rfl] using pc, regs, mem, live, df, shape⟩

end Crypto.Kzg.CellChallenge.X86_64
