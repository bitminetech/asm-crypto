import Proofs.KzgCellChallenge.RISCVRecordBody
import Proofs.KzgCellChallenge.RISCVCommitLoop

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Poly1305.RISCV64 (Op Replay loaded CodeGrants DataGrants dataEvents data_grants_of_events fragment_replay execute)

structure RecordLoop {image : Image} {base : Addr} (c : Invocation image base) (i : Nat) (s : CPU) : Prop where
  view : MemoryView c s.mem
  pc : s.pc = base + 304#64
  request : s.reg 18#5 = c.request.base
  index : s.reg 23#5 = BitVec.ofNat 64 i
  limit : s.reg 21#5 = BitVec.ofNat 64 c.args.entries.size
  dest : s.reg 22#5 = recordDest c i
  result : s.reg 9#5 = c.cpu.reg 10#5
  work : s.reg 19#5 = c.cpu.reg 12#5
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64
  rows : ∀ j : Fin c.args.entries.size, j.val < i →
    ByteSpan s.mem (recordDest c j.val) (encodeEntry c.args.entries[j])

def recordChecked (s : CPU) := execute Loop.records.guard s
def recordTurn (s : CPU) := execute Loop.records.back (recordFinished (recordChecked s))
def recordTurnOps : List Op := Loop.records.guard ++ recordBodyOps ++ Loop.records.back

theorem record_guard {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : RecordLoop c i s) (within : i ≤ c.args.entries.size) :
    let t := recordChecked s
    t.pc = (if i = c.args.entries.size then base + 530#64 else base + 308#64) ∧
      t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have extent := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at extent
  have nFit : c.args.entries.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  have limit : s.reg (21 : Reg) = BitVec.ofNat 64 c.args.entries.size := loop.limit
  unfold recordChecked
  rw [guard_effect]
  simp only [Loop.limit, limit, loop.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nFit, Nat.mod_eq_of_lt iFit]
  refine ⟨?_, trivial, fun _ => rfl⟩
  by_cases finished : i = c.args.entries.size
  · simp only [if_pos finished, if_pos (by omega : c.args.entries.size ≤ i), loop.pc, Loop.stop, Loop.head,
      BitVec.add_assoc]
    rfl
  · simp only [if_neg finished, if_neg (by omega : ¬c.args.entries.size ≤ i), loop.pc, BitVec.add_assoc]
    rfl

private theorem record_back_register (s : CPU) (r : Reg) (away : r ≠ 23#5) :
    (execute Loop.records.back s).reg r = s.reg r := by
  rw [back_effect s .records]
  simp only [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]
  by_cases zero : r = 0#5
  · simp [zero]
  · have neNat : r.toNat ≠ 23 := by
      intro eq
      exact away (BitVec.eq_of_toNat_eq eq)
    simp [zero, neNat, Vector.getElem_set, eq_comm]

private theorem record_back_count (s : CPU) :
    (execute Loop.records.back s).reg 23#5 = s.reg 23#5 + 1#64 := by
  rw [back_effect s .records]
  simp (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Vector.getElem_set]

private theorem record_back_pc (s : CPU) :
    (execute Loop.records.back s).pc = s.pc + (-222#64) := by
  have d : BitVec.ofInt 64 ((Loop.records.head : Int) - Loop.records.tailSite) = -222#64 := by decide +kernel
  rw [back_effect s .records, d]

private theorem record_back_mem (s : CPU) :
    (execute Loop.records.back s).mem = s.mem := by rw [back_effect s .records]; rfl

private theorem guard_rights (s : CPU) : DataGrants Loop.records.guard s := by
  apply data_grants_of_events
  simp [Loop.guard, dataEvents, scalar, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

private theorem latch_rights (s : CPU) : DataGrants Loop.records.back s := by
  apply data_grants_of_events
  simp [Loop.back, dataEvents, scalar, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

attribute [local irreducible] copies payloadFinished recordFinished

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem record_round {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : RecordLoop c i s) (inside : i < c.args.entries.size)
    (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s) :
    ∃ seen, Replay image.chunks base s recordTurnOps seen (recordTurn s) ∧ RecordLoop c (i + 1) (recordTurn s) ∧
      ∀ p, ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (recordOffset c.args i) 2112).Contains p →
        (recordTurn s).mem.cells p = s.mem.cells p := by
  let j : Fin c.args.entries.size := ⟨i, inside⟩
  let checked := recordChecked s
  let body := recordFinished checked
  let out := recordTurn s
  let work := c.args.work (c.cpu.reg 12#5)
  have g := record_guard loop (by omega)
  have ready : RecordArgs c j checked := ⟨g.2.1.symm ▸ loop.view,
    (g.2.2 _).trans loop.request, (g.2.2 _).trans loop.index, (g.2.2 _).trans loop.dest⟩
  have atBody : checked.pc = base + 308#64 := by
    rw [show checked.pc = _ from g.1, if_neg (by omega)]
  obtain ⟨cobs, cpath⟩ := fragment_replay (exact_control image .records).1 loop.pc code exec (guard_rights s)
  obtain ⟨ccode, cexec⟩ := cpath.keeps_code code exec
  obtain ⟨bobs, bpath, built⟩ := record_body ready atBody ccode cexec
  obtain ⟨bcode, bexec⟩ := bpath.keeps_code ccode cexec
  obtain ⟨robs, rpath⟩ := fragment_replay (exact_control image .records).2 built.pc bcode bexec (latch_rights body)
  have noChange : out.mem = body.mem := record_back_mem body
  have outside (p : Addr) (away : ¬(regionSlice work (recordOffset c.args i) 2112).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    rw [noChange]
    exact (built.outside p away).trans (congrArg (fun m : Arm64.Memory => m.cells p) g.2.1)
  have preserved (r : Reg) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h14 : r ≠ 14#5)
      (h15 : r ≠ 15#5) (h22 : r ≠ 22#5) (h23 : r ≠ 23#5) : out.reg r = s.reg r :=
    (record_back_register body r h23).trans ((built.regs r h5 h6 h7 h14 h15 h22).trans (g.2.2 r))
  have counter : out.reg 23#5 = BitVec.ofNat 64 (i + 1) := by
    rw [show out.reg 23#5 = body.reg 23#5 + 1#64 from record_back_count body,
      show body.reg 23#5 = checked.reg 23#5 from built.regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), show checked.reg 23#5 = s.reg 23#5 from g.2.2 _, loop.index, BitVec.ofNat_add]
  have nextPC : out.pc = base + 304#64 := by
    rw [show out.pc = body.pc + (-222#64) from record_back_pc body,
      show body.pc = base + 526#64 from built.pc, BitVec.add_assoc]
    rfl
  have nextDest : out.reg 22#5 = recordDest c (i + 1) :=
    (record_back_register body _ (by decide)).trans built.cursor
  have valid := c.geometry.valid work (List.mem_append_right _ (by simp [work, exclusive]))
  refine ⟨_, cpath.append (bpath.append rpath), ⟨noChange.symm ▸ built.view, nextPC,
    (preserved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.request,
    counter, (preserved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.limit,
    nextDest, (preserved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.result,
    (preserved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.work,
    (preserved _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans loop.stack,
    ?_⟩, outside⟩
  intro k prior
  by_cases latest : k.val = i
  · have same : k = j := Fin.eq_of_val_eq latest
    subst k
    rw [noChange]
    exact built.bytes
  · have room : recordOffset c.args i + 2112 ≤ work.bytes := by
      change _ ≤ workExtent _ _
      unfold recordOffset workExtent inputExtent
      omega
    have ordered : recordOffset c.args k.val + 2112 ≤ recordOffset c.args i := by
      unfold recordOffset
      omega
    have apart := regionSlices_disjoint work (recordOffset c.args k.val) 2112 (recordOffset c.args i) 2112 valid ordered room
    have left := regionSlice_valid work (recordOffset c.args k.val) 2112 valid (by omega)
    intro octet
    have atByte := caller_region_contains_offset _ left octet.val (by simpa only [encodeEntry_size] using octet.isLt)
    have same := outside _ (fun hit => apart _ ⟨atByte, hit⟩)
    exact (read8_of_cell _ same).trans (loop.rows k (by omega) octet)

def recordLoopOps : Nat → List Op
  | 0 => []
  | n + 1 => recordLoopOps n ++ recordTurnOps

theorem replay_records {image : Image} {base : Addr} {c : Invocation image base} {s : CPU} {i : Nat}
    (loop : RecordLoop c i s) (code : loaded image.chunks base s) (exec : CodeGrants image.chunks base s)
    (rounds : Nat) (within : i + rounds ≤ c.args.entries.size) :
    ∃ out obs, Replay image.chunks base s (recordLoopOps rounds) obs out ∧ RecordLoop c (i + rounds) out ∧
      ∀ p, (∀ j, i ≤ j → j < i + rounds →
        ¬(regionSlice (c.args.work (c.cpu.reg 12#5)) (recordOffset c.args j) 2112).Contains p) →
        out.mem.cells p = s.mem.cells p := by
  induction rounds with
  | zero => exact ⟨s, [], .nil s, loop, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨middle, frontObs, front, state, keep⟩ := ih (by omega)
    have inside : i + n < c.args.entries.size := by omega
    obtain ⟨middleCode, middleExec⟩ := front.keeps_code code exec
    obtain ⟨tailObs, tail, next, same⟩ := record_round state inside middleCode middleExec
    refine ⟨recordTurn middle, frontObs ++ tailObs, front.append tail, next, ?_⟩
    intro p avoid
    exact (same p (avoid (i + n) (by omega) (by omega))).trans
      (keep p (fun j lo hi => avoid j lo (by omega)))

theorem record_exit {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (loop : RecordLoop c c.args.entries.size s) (code : loaded image.chunks base s)
    (exec : CodeGrants image.chunks base s) :
    ∃ observed, Replay image.chunks base s Loop.records.guard observed (recordChecked s) ∧
      (recordChecked s).pc = base + 530#64 ∧ (recordChecked s).mem = s.mem ∧
        ∀ r, (recordChecked s).reg r = s.reg r := by
  obtain ⟨observed, run⟩ := fragment_replay (exact_control image .records).1 loop.pc code exec (guard_rights s)
  exact ⟨observed, run, by simpa only [if_pos rfl] using record_guard loop (Nat.le_refl _)⟩

def recordReset (s : CPU) := execute reset (commitmentChecked s)

theorem enter_records {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (loop : CommitmentLoop c c.args.commitments.size s) (code : loaded image.chunks base s)
    (exec : CodeGrants image.chunks base s) :
    ∃ seen, Replay image.chunks base s (Loop.commitments.guard ++ reset) seen (recordReset s) ∧
      RecordLoop c 0 (recordReset s) ∧ (recordReset s).mem = s.mem := by
  let t := commitmentChecked s
  let out := recordReset s
  obtain ⟨first, past, pc, mem, regs⟩ := commitment_exit loop code exec
  obtain ⟨nextCode, nextExec⟩ := past.keeps_code code exec
  have empty : DataGrants reset t := by
    apply data_grants_of_events
    simp [reset, dataEvents, scalar, liftInstruction, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]
  obtain ⟨next, replay⟩ := fragment_replay (exact_reset image) pc nextCode nextExec empty
  have same : out.mem = s.mem := by
    change (execute reset t).mem = _
    rw [reset_effect]
    exact mem
  have head : out.pc = base + 304#64 := by
    change (execute reset t).pc = _
    rw [reset_effect]
    change t.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have zero : out.reg 23#5 = BitVec.ofNat 64 0 := by
    change (execute reset t).reg 23#5 = _
    rw [reset_effect]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have kept (r : Reg) (away : r ≠ 23#5) : out.reg r = s.reg r := by
    change (execute reset t).reg r = _
    rw [reset_effect, Crypto.RISCV64.reg_put]
    by_cases zeroReg : r = (0 : Reg)
    · rw [if_pos zeroReg, zeroReg]; exact (Crypto.RISCV64.reg_zero s).symm
    · rw [if_neg zeroReg, if_neg away, Crypto.RISCV64.reg_advance]
      exact regs r
  have cursor : out.reg 22#5 = recordDest c 0 := by
    rw [kept _ (by decide), loop.dest]
    rfl
  exact ⟨first ++ next, past.append replay, ⟨same.symm ▸ loop.view, head,
    (kept _ (by decide)).trans loop.request, zero, (kept _ (by decide)).trans loop.count, cursor,
    (kept _ (by decide)).trans loop.result, (kept _ (by decide)).trans loop.work,
    (kept _ (by decide)).trans loop.stack, fun _ h => (Nat.not_lt_zero _ h).elim⟩, same⟩

end Crypto.Kzg.CellChallenge.RISCV64
