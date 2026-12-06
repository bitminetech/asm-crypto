import Proofs.KzgCellChallenge.X86RecordBody
import Proofs.KzgCellChallenge.X86CommitLoop

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace Crypto.Kzg.CellChallenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure RecordLoop {image : Image} {base : Val} (c : Invocation image base) (i : Nat) (s : Cpu) : Prop where
  view : View c s.mem
  pc : s.rip = base + 182#64
  request : s.regs.get .rbp = c.request.base
  index : s.regs.get .r15 = BitVec.ofNat 64 i
  limit : s.regs.get .r14 = BitVec.ofNat 64 c.args.entries.size
  dest : s.regs.get .rdi = recordDest c i
  result : s.regs.get .rbx = c.cpu.regs.get .rdi
  work : s.regs.get .r12 = c.cpu.regs.get .rdx
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : s.ms = none
  df : s.flags.df = false
  rows : ∀ j : Fin c.args.entries.size, j.val < i →
    ByteSpan (byteView s.mem) (recordDest c j.val) (encodeEntry c.args.entries[j])

def recordGuard (s : Cpu) : Cpu := run Loop.records.guard s
def recordLatch (s : Cpu) : Cpu := run Loop.records.tailOps s

structure RecordTrace {image : Image} {base : Val} (c : Invocation image base) (i : Nat)
    (s out : Cpu) (events : List Crypto.X86_64.Event) : Prop where
  body : ∃ (body cellsDone : Cpu) (j : Fin c.args.entries.size), j.val = i ∧
    RecordBody c j (recordGuard s) body ∧ PayloadDone c j false (afterIndices (recordGuard s)) cellsDone ∧
    out = recordLatch body ∧
    events = eventsFor Loop.records.guard s ++ recordBodyEvents (recordGuard s) cellsDone ++
      eventsFor Loop.records.tailOps body

inductive RecordsTrace {image : Image} {base : Val} (c : Invocation image base) :
    Nat → Nat → Cpu → Cpu → List Crypto.X86_64.Event → Prop where
  | nil (i : Nat) (s : Cpu) : RecordsTrace c i 0 s s []
  | snoc {i n : Nat} {s mid out : Cpu} {head tail : List Crypto.X86_64.Event} :
    RecordsTrace c i n s mid head → RecordLoop c (i + n) mid → RecordTrace c (i + n) mid out tail →
    RecordsTrace c i (n + 1) s out (head ++ tail)

theorem record_guard {image : Image} {base : Val} {c : Invocation image base} {s : Cpu} {i : Nat}
    (loop : RecordLoop c i s) (within : i ≤ c.args.entries.size) :
    let t := recordGuard s
    t.rip = (if i = c.args.entries.size then base + 259#64 else base + 187#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ t.flags.df = false := by
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have nFit : c.args.entries.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  have atExit : s.rip + BitVec.ofNat 64 (Loop.records.stop - Loop.records.head) = base + 259#64 := by
    rw [loop.pc, BitVec.add_assoc]
    rfl
  have safe : canonical (s.rip + BitVec.ofNat 64 (Loop.records.stop - Loop.records.head)) = true := by
    rw [atExit]
    exact canonical_text c (off := 259) (by decide)
  have g := guard_effect s .records loop.live safe
  refine ⟨?_, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.trans loop.df⟩
  change (run Loop.records.guard s).rip = _
  rw [g.1, atExit]
  simp only [Loop.limit, loop.limit, loop.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit,
    Nat.mod_eq_of_lt iFit, loop.pc, BitVec.add_assoc]
  have stop : c.args.entries.size ≤ i ↔ i = c.args.entries.size := by omega
  by_cases ended : i = c.args.entries.size
  · simp [ended, stop]
  · simp [ended, stop]

theorem exact_record_loop (image : Image) :
    checkSequence image 179 resetCode = true ∧
    checkSequence image 182 Loop.records.guard = true ∧
    checkSequence image 253 Loop.records.tailOps = true := by
  cases image <;> decide +kernel

private theorem latch_ready {image : Image} {base : Val} (c : Invocation image base)
    {s : Cpu} (pc : s.rip = base + 253#64) (live : s.ms = none) :
    Ready c.authority s Loop.records.tailOps := by
  let added : Instr := ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩
  let jumped : Instr := ⟨.jmp (.rel (-77#64)), 2⟩
  have effect := add_imm_q s .r15 1#64 live
  have next : (step added s).rip = base + 257#64 := by
    change (step ⟨.bin .add .q (.reg .r15) (.imm 1#64), 4⟩ s).rip = _
    rw [effect, pc, BitVec.add_assoc]
    rfl
  have alive : (step added s).ms = none := congrArg Cpu.ms effect |>.trans live
  change Ready c.authority s [added, jumped]
  exact ready_none c (off := 253) pc (by decide) live rfl (ready_none c (off := 257) next (by decide) alive rfl trivial)

theorem record_round {image : Image} {base : Val} {c : Invocation image base} {s : Cpu} {i : Nat}
    (loop : RecordLoop c i s) (inside : i < c.args.entries.size) (code : loaded (chunks image) base s) :
    ∃ out events, LinkedReplay (family image base) c.authority s events out ∧ RecordLoop c (i + 1) out ∧
      RecordTrace c i s out events ∧
      ∀ p, ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (recordOffset c.args i) 2112).Contains p →
        out.mem.read p = s.mem.read p := by
  let j : Fin c.args.entries.size := ⟨i, inside⟩
  let checked := recordGuard s
  let work := c.args.work (c.cpu.regs.get .rdx)
  have g := record_guard loop (by omega)
  have atBody : checked.rip = base + 187#64 := by rw [show checked.rip = _ from g.1, if_neg (by omega)]
  have regs (r : GPR) : checked.regs.get r = s.regs.get r := congrArg (fun f => f.get r) g.2.1
  have ready : RecordArgs c j checked :=
    ⟨g.2.2.1.symm ▸ loop.view, (regs _).trans loop.request, (regs _).trans loop.index,
      (regs _).trans loop.dest, g.2.2.2.1, g.2.2.2.2⟩
  obtain ⟨gobs, gpath, _, shapeG⟩ := replay_sequence (exact_record_loop image).2.1 loop.pc c.wrapper_authority code
    (guard_ready c .records s loop.pc loop.live)
  obtain ⟨body, bobs, bpath, built, cells, cellsDone, shapeB⟩ := record_body ready atBody (gpath.keeps_code c.wrapper_authority code)
  let out := recordLatch body
  have front := gpath.append bpath
  have head : body.rip + BitVec.ofInt 64 ((Loop.records.head : Int) - Loop.records.tailSite) = base + 182#64 := by
    rw [built.pc, BitVec.add_assoc]
    rfl
  have safe : canonical (body.rip + BitVec.ofInt 64 ((Loop.records.head : Int) - Loop.records.tailSite)) = true := by
    rw [head]
    exact canonical_text c (off := 182) (by decide)
  have back := back_effect body .records built.live safe
  obtain ⟨tobs, tail, _, shapeT⟩ := replay_sequence (exact_record_loop image).2.2 built.pc c.wrapper_authority
    (front.keeps_code c.wrapper_authority code) (latch_ready c built.pc built.live)
  have unchanged : out.mem = body.mem := back.2.2.1
  have outside (p : Val) (away : ¬(regionSlice work (recordOffset c.args i) 2112).Contains p) :
      out.mem.read p = s.mem.read p := by
    rw [unchanged]
    exact (built.outside p away).trans (congrArg (fun m : Mem => m.read p) g.2.2.1)
  have bank : out.regs = body.regs.set .r15 (body.regs.get .r15 + 1#64) := back.2.1
  have keep (r : GPR) (counter : r ≠ .r15) (ax : r ≠ .rax) (si : r ≠ .rsi) (di : r ≠ .rdi) (cx : r ≠ .rcx) :
      out.regs.get r = s.regs.get r := by
    rw [bank, Regs.get_set_ne _ _ _ _ (Ne.symm counter), built.regs r ax si di cx, regs]
  have count : out.regs.get .r15 = BitVec.ofNat 64 (i + 1) := by
    rw [bank, Regs.get_set_same, built.regs _ (by decide) (by decide) (by decide) (by decide),
      regs, loop.index, BitVec.ofNat_add]
  have dest : out.regs.get .rdi = recordDest c (i + 1) := by
    rw [bank, Regs.get_set_ne _ _ _ _ (by decide : GPR.r15 ≠ .rdi)]
    exact built.dest
  have valid := c.geometry.valid work (List.mem_append_right _ (by simp [work, exclusive]))
  refine ⟨out, _, front.append tail, ⟨unchanged.symm ▸ built.view, back.1.trans head,
    (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.request,
    count, (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.limit,
    dest, (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.result,
    (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
    (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.stack,
    back.2.2.2.1, back.2.2.2.2.trans built.df, ?_⟩,
    ⟨body, cells, j, rfl, built, cellsDone, rfl, by rw [shapeG, shapeB, shapeT]⟩, outside⟩
  intro k before
  by_cases latest : k.val = i
  · have eq : k = j := Fin.eq_of_val_eq latest
    subst k
    rw [unchanged]
    exact built.bytes
  · have fits : recordOffset c.args i + 2112 ≤ work.bytes := by
      change _ ≤ workExtent _ _
      unfold recordOffset workExtent inputExtent
      omega
    have ordered : recordOffset c.args k.val + 2112 ≤ recordOffset c.args i := by unfold recordOffset; omega
    have apart := regionSlices_disjoint work (recordOffset c.args k.val) 2112 (recordOffset c.args i) 2112 valid ordered fits
    have atWord := regionSlice_valid work (recordOffset c.args k.val) 2112 valid (by omega)
    intro octet
    have point := caller_region_contains_offset _ atWord octet.val (by simpa only [encodeEntry_size] using octet.isLt)
    have mem := outside _ (fun hit => apart _ ⟨point, hit⟩)
    have prior := loop.rows k (by omega) octet
    simpa only [byteView_read] using mem.trans (by simpa only [byteView_read] using prior)

theorem replay_records {image : Image} {base : Val} {c : Invocation image base} {s : Cpu} {i : Nat}
    (loop : RecordLoop c i s) (code : loaded (chunks image) base s)
    (rounds : Nat) (within : i + rounds ≤ c.args.entries.size) :
    ∃ out obs, LinkedReplay (family image base) c.authority s obs out ∧ RecordLoop c (i + rounds) out ∧
      RecordsTrace c i rounds s out obs ∧
      ∀ p, (∀ j, i ≤ j → j < i + rounds →
        ¬(regionSlice (c.args.work (c.cpu.regs.get .rdx)) (recordOffset c.args j) 2112).Contains p) →
        out.mem.read p = s.mem.read p := by
  induction rounds with
  | zero => exact ⟨s, [], .nil s, loop, .nil i s, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨middle, frontObs, front, state, past, keep⟩ := ih (by omega)
    have inside : i + n < c.args.entries.size := by omega
    obtain ⟨out, tailObs, tail, next, shape, same⟩ := record_round state inside
      (front.keeps_code c.wrapper_authority code)
    refine ⟨out, frontObs ++ tailObs, front.append tail, next, .snoc past state shape, ?_⟩
    intro p avoid
    exact (same p (avoid (i + n) (by omega) (by omega))).trans
      (keep p (fun j lo hi => avoid j lo (by omega)))

theorem record_exit {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (loop : RecordLoop c c.args.entries.size s) (code : loaded (chunks image) base s) :
    ∃ observed, LinkedReplay (family image base) c.authority s observed (recordGuard s) ∧
      (recordGuard s).rip = base + 259#64 ∧ (recordGuard s).regs = s.regs ∧ (recordGuard s).mem = s.mem ∧
      (recordGuard s).ms = none ∧ (recordGuard s).flags.df = false ∧
      observed = eventsFor Loop.records.guard s := by
  obtain ⟨observed, run, _, shape⟩ := replay_sequence (exact_record_loop image).2.1 loop.pc
    c.wrapper_authority code (guard_ready c .records s loop.pc loop.live)
  obtain ⟨pc, regs, mem, live, df⟩ := record_guard loop (Nat.le_refl _)
  exact ⟨observed, run, by simpa only [if_pos rfl] using pc, regs, mem, live, df, shape⟩

def recordReset (s : Cpu) := run resetCode (commitGuard s)

theorem enter_records {image : Image} {base : Val} {c : Invocation image base} {s : Cpu}
    (loop : CommitmentLoop c c.args.commitments.size s) (code : loaded (chunks image) base s) :
    ∃ seen, LinkedReplay (family image base) c.authority s seen (recordReset s) ∧
      RecordLoop c 0 (recordReset s) ∧ (recordReset s).mem = s.mem ∧
      seen = eventsFor Loop.commitments.guard s ++ eventsFor resetCode (commitGuard s) := by
  let t := commitGuard s
  let out := recordReset s
  obtain ⟨first, past, pc, regs, mem, active, df, firstShape⟩ := commitment_exit loop code
  obtain ⟨last, replay, _, lastShape⟩ := replay_sequence (exact_record_loop image).1 pc c.wrapper_authority
    (past.keeps_code c.wrapper_authority code) (reset_ready c t pc active)
  have rt := reset_effect t active
  have same : out.mem = s.mem := rt.2.2.1.trans mem
  have head : out.rip = base + 182#64 := by
    rw [show out.rip = t.rip + 3#64 from rt.1, pc, BitVec.add_assoc]
    rfl
  have regEq : out.regs = t.regs.set .r15 0#64 := rt.2.1
  have zero : out.regs.get .r15 = BitVec.ofNat 64 0 := by rw [regEq, Regs.get_set_same]
  have kept (r : GPR) (away : r ≠ .r15) : out.regs.get r = s.regs.get r := by
    rw [regEq, Regs.get_set_ne _ _ _ _ (Ne.symm away), regs]
  have cursor : out.regs.get .rdi = recordDest c 0 := by
    rw [kept _ (by decide), loop.dest]
    rfl
  exact ⟨first ++ last, past.append replay, ⟨same.symm ▸ loop.view, head,
    (kept _ (by decide)).trans loop.request, zero, (kept _ (by decide)).trans loop.records, cursor,
    (kept _ (by decide)).trans loop.result, (kept _ (by decide)).trans loop.work,
    (kept _ (by decide)).trans loop.stack, rt.2.2.2.1, rt.2.2.2.2.trans df,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩, same, by rw [firstShape, lastShape]⟩

end Crypto.Kzg.CellChallenge.X86_64
