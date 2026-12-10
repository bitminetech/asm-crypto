import Proofs.BlsFpPow.X86StandardTableOperands
import Proofs.BlsFpPow.X86PrecomputeStep

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open Crypto.BlsFpPow.X86_64 (localStack tableAddressAt tableLatch table_latch_effect)
open Crypto.Poly1305.X86_64 (DataGrants)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFpNeg (Words)
open EthLib.Cryptography.Bls (Fp)

theorem prepare_grants (a : Authority) (s : Cpu) : DataGrants a tableArgs s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem latch_grants (a : Authority) (s : Cpu) : DataGrants a tableLatch s :=
  ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def tableStep (s : Cpu) (base : Val) : Cpu :=
  execute tableLatch (productOutput base 0 (execute tableArgs s))

private theorem table_value_next {base : Val} (c : Invocation false base) (n : Nat) :
    referenceValue (tableValue c n) (tableValue c 1) = tableValue c (n + 1) := by
  change referenceValue (fromFp (Fp.powNat (fpInput c) n)) (fromFp (Fp.powNat (fpInput c) 1)) = _
  rw [fp_power_one]
  exact table_next (fpInput c) n

private theorem advance_index (i : Fin 16) :
    BitVec.ofNat 64 (i.val + 1) = BitVec.ofNat 64 i.val + 1#64 := by
  rw [BitVec.ofNat_add]

private theorem advance_cursor (sp : Val) (n : Nat) :
    tableAddressAt sp n + 48#64 = tableAddressAt sp (n + 1) := by
  unfold tableAddressAt
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  congr 2

set_option maxRecDepth 16000 in
private theorem table_branch_target {base : Val} (c : Invocation false base) {s : Cpu} (pc : s.rip = base + 204#64) :
    canonical (s.rip + 14#64 - 31#64) = true := by
  rw [pc, show base + 204#64 + 14#64 - 31#64 = base + BitVec.ofNat 64 187 by bv_omega]
  exact (c.wrapperRights.code 187 (by decide +kernel)).1

def tableStepEvents (base : Val) (s : Cpu) : List Event :=
  let prepared := execute tableArgs s
  let returned := productOutput base 0 prepared
  (publicEvents tableArgs s ++ productEvents base 0 prepared) ++ publicEvents tableLatch returned

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem table_step_exact {base : Val} (c : Invocation false base) {s : Cpu} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    Native false base c.authority s (tableStepEvents base s) (tableStep s base) ∧
      TableAt c (tableStep s base) (i.val + 1) ∧
      Crypto.BlsFpMul.X86_64.StandardCall.Inputs (entryState false base 0 (execute tableArgs s)) (calleeBase false base) ∧
      (productOutput base 0 (execute tableArgs s)).rip = base + BitVec.ofNat 64 204 := by
  let old : Fin 16 := ⟨i.val - 1, by have := i.isLt; omega⟩
  let prepared := execute tableArgs s
  let returned := productOutput base 0 prepared
  let out := execute tableLatch returned
  have initialPC : s.rip = base + BitVec.ofNat 64 187 := by simpa only [if_pos i.isLt] using current.pc
  have setup := prepare_table s i.val (by omega) current.frame.active current.cursor
  have atProduct : prepared.rip = callAddress base 0 := by
    rw [setup.pc, initialPC, BitVec.add_assoc]
    rfl
  have args := prepare_operands c i starts current
  have moves := replay_fragment_events (table_sites false).2.1 initialPC code c.wrapperRights
    (prepare_grants c.authority s) args.active
  obtain ⟨words, product, result, input⟩ := execute_product_exact c 0 (digitSlot i) (digitSlot old) (digitSlot 1) (by intro h; have := congrArg Fin.val h; simp [digitSlot, old] at this; omega) (by intro h; have := congrArg Fin.val h; simp [digitSlot] at this; omega) args
    atProduct (moves.keeps_code c.wrapperRights code) (moves.keeps_code c.productRights child)
  have before := (Native.ofWrapper moves).append product
  have returnedPC : returned.rip = base + BitVec.ofNat 64 204 := by
    rw [result.returnPC, returnAddress, callAddress, BitVec.add_assoc]
    rfl
  have preserved := result.keeps_registers
  have retIndex : returned.regs.get .r12 = BitVec.ofNat 64 i.val :=
    preserved.2.2.1.trans ((setup.saved .r12 (by decide) (by decide) (by decide)).trans current.index)
  have retStack : returned.regs.get .rsp = s.regs.get .rsp := result.stack.trans setup.stack
  have retCursor : returned.regs.get .r13 = tableAddressAt (s.regs.get .rsp) i.val :=
    preserved.2.2.2.1.trans ((setup.saved .r13 (by decide) (by decide) (by decide)).trans current.cursor)
  have update := table_latch_effect returned i result.result.live retIndex (table_branch_target c returnedPC)
  have latch := replay_fragment_events (table_sites false).2.2.1 returnedPC (before.keeps_code c.wrapperRights code)
    c.wrapperRights (latch_grants c.authority returned) update.live
  have retDest := preserved.1.trans ((setup.saved .rbx (by decide) (by decide) (by decide)).trans current.frame.output)
  have retExp := preserved.2.1.trans ((setup.saved .rbp (by decide) (by decide) (by decide)).trans current.frame.exponent)
  refine ⟨before.append (Native.ofWrapper latch), ⟨⟨?_, update.live,
    (update.other .rbx (by decide) (by decide)).trans retDest,
    (update.other .rbp (by decide) (by decide)).trans retExp, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, input, returnedPC⟩
  · exact (update.other .rsp (by decide) (by decide)).trans (result.stack.trans args.stack)
  · change OutsideFrame c.cpu out.mem
    rw [update.memory]
    exact result.keeps_outside_frame args (by rw [setup.memory]; exact current.frame.external)
  · change SavedIntact c.cpu out.mem
    rw [update.memory]
    have same := result.preserves_region args (child_saved_separate c) (slot_saved_separate c (digitSlot i))
    intro p inside
    have original := same p inside
    rw [setup.memory] at original
    exact original.trans (current.frame.saved p inside)
  · change out.regs.get .r12 = _
    rw [update.count, retIndex, advance_index]
  · change out.regs.get .r13 = tableAddressAt (out.regs.get .rsp) _
    rw [update.other .rsp (by decide) (by decide), retStack, update.cursor, retCursor, advance_cursor]
  · change out.rip = _
    rw [update.pc, returnedPC]
    by_cases more : i.val + 1 < 16 <;> simp only [more, if_true, if_false] <;> bv_omega
  · intro j fit
    change (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs out.mem (slot c.cpu (digitSlot j)).base).value = _
    rw [update.memory]
    by_cases same : j = i
    · subst j
      have written : slotWords c.cpu returned (digitSlot i) = words := by
        change Crypto.BlsFpMul.X86_64.StandardCall.readLimbs returned.mem (slot c.cpu (digitSlot i)).base = _
        rw [← args.output]
        exact result.written
      have earlier : old.val < i.val := by change i.val - 1 < i.val; omega
      have val := result.slot_value args
      change words.value = referenceValue (slotWords c.cpu prepared (digitSlot old)).value
        (slotWords c.cpu prepared (digitSlot 1)).value at val
      change (slotWords c.cpu returned (digitSlot i)).value = _
      rw [written, val]
      have beforeMemory : prepared.mem = s.mem := setup.memory
      simp only [slotWords, beforeMemory]
      rw [show (Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c.cpu (digitSlot old)).base).value =
          tableValue c old.val from current.entries _ earlier,
        show (Crypto.BlsFpMul.X86_64.readLimbs s.mem (slot c.cpu (digitSlot 1)).base).value =
          tableValue c 1 from current.entries _ (by change 1 < i.val; omega),
        table_value_next]
      congr 1
      change i.val - 1 + 1 = i.val
      omega
    · have earlier : j.val < i.val := by
        have neq : j.val ≠ i.val := fun h => same (Fin.ext h)
        omega
      have diff : (slot c.cpu (digitSlot i)).Disjoint (slot c.cpu (digitSlot j)) :=
        fun p h => slot_separate c (digitSlot j) (digitSlot i) (by change j.val + 1 < i.val + 1; omega) p ⟨h.2, h.1⟩
      have bytes := result.preserves_region args (child_stack_slot c (digitSlot j)) diff
      have preservedWords := read_words_eq bytes (slot_valid c (digitSlot j)) (by change 48 ≤ 48; decide)
      rw [preservedWords, setup.memory]
      exact current.entries j earlier

theorem table_step {base : Val} (c : Invocation false base) {s : Cpu} (i : Fin 16) (starts : 2 ≤ i.val)
    (current : TableAt c s i.val) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    ∃ events, Native false base c.authority s events (tableStep s base) ∧ TableAt c (tableStep s base) (i.val + 1) := by
  obtain ⟨path, after, _⟩ := table_step_exact c i starts current code child
  exact ⟨_, path, after⟩

def precompute (s : Cpu) (base : Val) : Nat → Cpu
  | 0 => s
  | n + 1 => tableStep (precompute s base n) base

theorem table_run {base : Val} (c : Invocation false base) {s : Cpu} (initial : TableAt c s 2) (n : Nat)
    (fits : n ≤ 14) (code : loaded (instructions false) base s) (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    ∃ events, Native false base c.authority s events (precompute s base n) ∧ TableAt c (precompute s base n) (2 + n) := by
  induction n with
  | zero => exact ⟨[], .done _ _ _ _, initial⟩
  | succ n ih =>
    obtain ⟨_, stages, current⟩ := ih (by omega)
    let i : Fin 16 := ⟨2 + n, by omega⟩
    obtain ⟨_, last, next⟩ := table_step c i (by change 2 ≤ 2 + n; omega) current
      (stages.keeps_code c.wrapperRights code) (stages.keeps_code c.productRights child)
    exact ⟨_, stages.append last, next⟩

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
