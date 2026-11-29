import Proofs.Keccak256.X86BlockGrants

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (operandAccess dataAccesses)
open Crypto.HMACSHA256.X86_64 (localAccesses saveSlots saveRegister storeSteps storeWord
  copySteps copyByte copySteps_prefix)
open Crypto.HKDFSHA256.X86_64 (store_reg store_imm)
open EthLib.Cryptography.Hash.Keccak

private theorem run_append (a b : List Instr) (cpu : Cpu) :
    runRoundCode (a ++ b) cpu = runRoundCode b (runRoundCode a cpu) := by
  simp only [runRoundCode, List.foldl_append]

def dataTrace : List Instr → Cpu → List DataAccess
  | [], _ => []
  | i :: rest, cpu => (localAccesses cpu i).getD [] ++ dataTrace rest (X86.step i cpu)

theorem dataTrace_append (a b : List Instr) (s : Cpu) :
    dataTrace (a ++ b) s = dataTrace a s ++ dataTrace b (runRoundCode a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (localAccesses s i).getD [] ++ dataTrace (tail ++ b) (X86.step i s) = _
    rw [ih]
    exact (List.append_assoc _ _ _).symm

theorem data_granted_iff (authority : Authority) (code : List Instr) (cpu : Cpu) :
    DataGranted authority code cpu ↔ ∀ a ∈ dataTrace code cpu, AllowedData authority a := by
  induction code generalizing cpu with
  | nil => simp [DataGranted, dataTrace]
  | cons i tail ih =>
    have tailKnown := ih (X86.step i cpu)
    unfold DataGranted dataTrace
    rw [tailKnown]
    simp only [List.mem_append, or_imp, forall_and]
    apply and_congr_left
    intro _
    cases known : localAccesses cpu i with
    | none => simp
    | some events => simp [AllowedData, forall_and]

def ReadBytes (authority : Authority) (base : Val) (n : Nat) : Prop :=
  ∀ i < n, AllowedData authority ⟨false, base + BitVec.ofNat 64 i, 1⟩

def WriteBytes (authority : Authority) (base : Val) (n : Nat) : Prop :=
  ∀ i < n, AllowedData authority ⟨true, base + BitVec.ofNat 64 i, 1⟩

theorem zeros_granted (authority : Authority) (cpu : Cpu) (total n : Nat) (limit : n ≤ total + 1)
    (fits : total < 2^64) (live : cpu.ms = none) (df : cpu.flags.df = false)
    (count : cpu.regs.get .rcx = BitVec.ofNat 64 total) (zero : cpu.regs.get .rax = 0#64)
    (writes : WriteWords authority (cpu.regs.get .rdi) total) :
    DataGranted authority (List.replicate n storeWord) cpu := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_add, data_granted_append, run_stores]
    refine ⟨ih (by omega), ?_⟩
    have previous := zero_prefix cpu total n (by omega) fits live df count zero
    apply (data_granted_iff _ _ _).mpr
    intro access present
    have obs : dataTrace [storeWord] (storeSteps cpu n) =
        if n = total then [] else [⟨true, wordAddress (cpu.regs.get .rdi) n, 8⟩] := by
      have remaining : ((BitVec.ofNat 64 (total - n) : Val) = 0#64) ↔ n = total := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total - n < 2^64)]
        change total - n = 0 ↔ n = total
        omega
      simp only [dataTrace, List.append_nil, localAccesses, storeWord, Instr.op, previous.count,
        remaining, previous.dest, Option.getD_some]
    change access ∈ dataTrace [_] _ at present
    rw [obs] at present
    by_cases done : n = total
    · simp [done] at present
    · have same := List.mem_singleton.mp (by simpa only [if_neg done] using present)
      subst access
      exact writes n (by omega)

theorem copies_granted (authority : Authority) (cpu : Cpu) (total n : Nat) (limit : n ≤ total + 1)
    (fits : total < 2^64) (live : cpu.ms = none) (df : cpu.flags.df = false)
    (count : cpu.regs.get .rcx = BitVec.ofNat 64 total)
    (apart : ∀ i < total, total ≤ (cpu.regs.get .rsi + BitVec.ofNat 64 i - cpu.regs.get .rdi).toNat)
    (reads : ReadBytes authority (cpu.regs.get .rsi) total)
    (writes : WriteBytes authority (cpu.regs.get .rdi) total) :
    DataGranted authority (List.replicate n copyByte) cpu := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_add, data_granted_append, run_copies]
    refine ⟨ih (by omega), ?_⟩
    have previous := copySteps_prefix cpu total n live df count fits apart (by omega)
    apply (data_granted_iff _ _ _).mpr
    intro access present
    have obs : dataTrace [copyByte] (copySteps cpu n) =
        if n = total then [] else [⟨false, cpu.regs.get .rsi + BitVec.ofNat 64 n, 1⟩,
          ⟨true, cpu.regs.get .rdi + BitVec.ofNat 64 n, 1⟩] := by
      have remaining : ((BitVec.ofNat 64 (total - n) : Val) = 0#64) ↔ n = total := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : total - n < 2^64)]
        change total - n = 0 ↔ n = total
        omega
      simp only [dataTrace, List.append_nil, localAccesses, copyByte, Instr.op, previous.remaining,
        remaining, previous.source, previous.dest, Option.getD_some]
    change access ∈ dataTrace [_] _ at present
    rw [obs] at present
    by_cases done : n = total
    · simp [done] at present
    · rw [if_neg done] at present
      rcases List.mem_cons.mp present with rfl | back
      · exact reads n (by omega)
      · have same := List.mem_singleton.mp back
        subst access
        exact writes n (by omega)

theorem guard_data (s : Cpu) (live : s.ms = none) :
    dataTrace blockGuard s =
      [⟨false, wordAddress (s.regs.get .rsp) 51, 8⟩, ⟨false, wordAddress (s.regs.get .rsp) 50, 8⟩] := by
  simp (config := { decide := true }) [blockGuard, dataTrace, localAccesses, dataAccesses, operandAccess,
    load_reg, live, wordAddress, Ea.addr, Ea.offset, Regs.get_set_ne]

theorem guard_granted (authority : Authority) (s : Cpu) (live : s.ms = none)
    (reads : ReadWords authority (s.regs.get .rsp) 62) : DataGranted authority blockGuard s := by
  apply (data_granted_iff _ _ _).mpr
  intro a present
  rw [guard_data s live] at present
  rcases List.mem_cons.mp present with rfl | back
  · exact reads 51 (by decide)
  · have same := List.mem_singleton.mp back
    subst a
    exact reads 50 (by decide)

private def pushSpans (stack : Val) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨true, stack - 8#64, 8⟩ :: pushSpans (stack - 8#64) n

private theorem pushed_trace (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    dataTrace (slots.map fun (reg, len) => ⟨.push .q (.reg reg), len⟩) s =
      pushSpans (s.regs.get .rsp) slots.length := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let moved := X86.step ⟨.push .q (.reg slot.1), slot.2⟩ s
    have frame : moved.regs.get .rsp = s.regs.get .rsp - 8#64 := by
      change (X86.step ⟨.push .q (.reg slot.1), slot.2⟩ s).regs.get .rsp = _
      rw [step_push_reg _ _ live]
      simp [Size.bytes]
    have moving : moved.ms = none := by
      change (X86.step ⟨.push .q (.reg slot.1), slot.2⟩ s).ms = _
      rw [step_push_reg _ _ live]
      exact live
    have next := ih moved moving
    rw [frame] at next
    exact congrArg (List.cons ⟨true, s.regs.get .rsp - 8#64, 8⟩) next

theorem prologue_data (s : Cpu) (live : s.ms = none) :
    dataTrace prologue s =
      [⟨true, wordAddress (frameBase s) 60, 8⟩, ⟨true, wordAddress (frameBase s) 59, 8⟩,
       ⟨true, wordAddress (frameBase s) 58, 8⟩, ⟨true, wordAddress (frameBase s) 57, 8⟩,
       ⟨true, wordAddress (frameBase s) 56, 8⟩, ⟨true, wordAddress (frameBase s) 55, 8⟩] := by
  rw [prologue, dataTrace_append, pushed_trace _ _ live]
  change pushSpans _ saveSlots.length ++ [] = _
  simp only [saveSlots, List.length_cons, List.length_nil, pushSpans, List.append_nil, wordAddress, frameBase]
  simp only [BitVec.sub_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem header_data (s : Cpu) (live : s.ms = none) :
    dataTrace header s =
      [⟨true, wordAddress (s.regs.get .rsp) 53, 8⟩,
       ⟨false, s.regs.get .rdi + 8#64, 8⟩, ⟨false, s.regs.get .rdi + 16#64, 8⟩,
       ⟨true, wordAddress (s.regs.get .rsp) 50, 8⟩,
       ⟨true, wordAddress (s.regs.get .rsp) 51, 8⟩,
       ⟨true, wordAddress (s.regs.get .rsp) 52, 8⟩] := by
  simp (config := { decide := true }) [dataTrace, header, localAccesses, dataAccesses, operandAccess,
    load_reg, store_reg, store_imm, reg_add, Regs.get_set_ne, wordAddress, Ea.addr, Ea.offset, live]

set_option maxRecDepth 8192 in
theorem initialization_granted {base : Val} (authority : Authority) (s : Cpu)
    (message : Crypto.Reference.ByteList) (entry : CallEntry base s message)
    (write : WriteWords authority (frameBase s) 61)
    (offset : AllowedData authority ⟨false, s.regs.get .rdi + 8#64, 8⟩)
    (count : AllowedData authority ⟨false, s.regs.get .rdi + 16#64, 8⟩) :
    DataGranted authority initializeCode s := by
  obtain ⟨_, _, _, stages⟩ := initialize_call s message entry
  have clearing := zeros_granted authority (zeroStarted s) 25 26 (by decide) (by decide)
    stages.live stages.df stages.count stages.value (by rw [stages.address]; exact fun i h => write i (by omega))
  unfold initializeCode
  simp only [data_granted_append, run_append, prologue_effect s entry.live]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, clearing⟩
  · apply (data_granted_iff _ _ _).mpr
    intro access seen
    rw [prologue_data s entry.live] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply write <;> decide
  · obtain ⟨stack, _, live, _, input⟩ := prologue_registers s .rdi (by decide)
    apply (data_granted_iff _ _ _).mpr
    intro access seen
    rw [header_data _ (live.trans entry.live), stack, input] at seen
    change access ∈ [⟨true, wordAddress (frameBase s) 53, 8⟩, ⟨false, s.regs.get .rdi + 8#64, 8⟩,
      ⟨false, s.regs.get .rdi + 16#64, 8⟩, ⟨true, wordAddress (frameBase s) 50, 8⟩,
      ⟨true, wordAddress (frameBase s) 51, 8⟩, ⟨true, wordAddress (frameBase s) 52, 8⟩] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact offset | exact count | (apply write; decide)
  · apply (data_granted_iff _ _ _).mpr
    intro a impossible
    exact (List.not_mem_nil impossible).elim

theorem full_blocks_granted {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (authority : Authority) (cpu : Cpu) (message : ByteArray) (fits : message.size < 2^64)
    (entry : FullBlockEntry base frame input digest message cpu 0)
    (payload : ReadWords authority input (message.size / 8)) (reads : ReadWords authority frame 62)
    (writes : WriteWords authority frame 62) (constants : ReadWords authority (base + 0x700#64) ROUNDS)
    (n : Nat) (within : n ≤ message.size / RATE_256) :
    DataGranted authority (fullBlocksCode code n) cpu := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have entire : RATE_256 * (n + 1) ≤ message.size := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < RATE_256)).mp within
    let current := runRoundCode (fullBlocksCode code n) cpu
    obtain ⟨ready, _, _⟩ := run_full_blocks identified cpu message fits entry n (by omega)
    obtain ⟨_, _, _, start⟩ := run_full_block identified current message fits n entire ready
    have guard := guard_granted authority current ready.live (ready.stack.symm ▸ reads)
    have blockRead : ReadWords authority (input + BitVec.ofNat 64 (RATE_256 * n)) 17 := by
      intro i bound
      have atWord : wordAddress (input + BitVec.ofNat 64 (RATE_256 * n)) i = wordAddress input (17 * n + i) := by
        rw [wordAddress, wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
        have offset : RATE_256 * n + 8 * i = 8 * (17 * n) + 8 * i := by
          change 136 * n + 8 * i = 8 * (17 * n) + 8 * i
          omega
        exact congrArg (fun a => input + BitVec.ofNat 64 a) offset
      rw [atWord]
      apply payload
      change 136 * (n + 1) ≤ message.size at entire
      omega
    have block := block_granted identified authority (runRoundCode blockGuard current)
      (fun i => Internal.laneAt message (RATE_256 * n + 8 * i)) start.entry
      (start.source.symm ▸ blockRead) (start.stack.symm ▸ reads) (start.stack.symm ▸ writes) constants
    rw [fullBlocksCode, data_granted_append, fullBlockCode, data_granted_append]
    exact ⟨ih (by omega), guard, block⟩

theorem copy_setup_data (s : Cpu) (live : s.ms = none) :
    dataTrace tailCopySetup s = [⟨false, wordAddress (s.regs.get .rsp) 51, 8⟩] := by
  simp (config := { decide := true }) [tailCopySetup, lea_buffer, remainderAddress, dataTrace, localAccesses,
    dataAccesses, operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, wordAddress, live]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem suffix_data (s : Cpu) (remaining : Nat) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rsp + 408#64) = BitVec.ofNat 64 remaining) :
    let scratch := s.regs.get .rsp + 200#64
    dataTrace suffixCode s =
      [⟨false, wordAddress (s.regs.get .rsp) 51, 8⟩,
       ⟨false, scratch + BitVec.ofNat 64 remaining, 1⟩, ⟨true, scratch + BitVec.ofNat 64 remaining, 1⟩,
       ⟨false, scratch + 135#64, 1⟩, ⟨true, scratch + 135#64, 1⟩,
       ⟨true, wordAddress (s.regs.get .rsp) 51, 8⟩, ⟨true, wordAddress (s.regs.get .rsp) 52, 8⟩] := by
  simp (config := { decide := true }) [suffixCode, suffixMarkers, dataTrace, localAccesses, dataAccesses, operandAccess,
    lea_buffer, remainderAddress, load_reg, xor_byte, firstMarker, lastMarker, store_imm,
    live, Regs.get_set_ne, Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc, count,
    Cpu.undefBit, wordAddress]

set_option maxRecDepth 8192 in
theorem tail_granted {base : Val} (authority : Authority) (s : Cpu) (message : ByteArray)
    (entry : TailEntry base s message)
    (payload : ReadBytes authority (s.regs.get .rsi) (message.size % RATE_256))
    (frameRead : ReadWords authority (s.regs.get .rsp) 62) (frameWrite : WriteWords authority (s.regs.get .rsp) 62)
    (read : ReadBytes authority (s.regs.get .rsp + 200#64) 136)
    (write : WriteBytes authority (s.regs.get .rsp + 200#64) 136)
    (zero : WriteWords authority (s.regs.get .rsp + 200#64) 17) :
    DataGranted authority (tailCode (message.size % RATE_256)) s := by
  let rem := message.size % RATE_256
  have short : rem < 136 := Nat.mod_lt _ (by decide)
  obtain ⟨_, _, state⟩ := prepare_tail s message entry
  have cleared := zeros_granted authority (tailInitial s) 17 18 (by decide) (by decide) state.zeroLive
    state.zeroDf state.zeroCount state.zeroValue (state.zeroDest.symm ▸ zero)
  have setup : DataGranted authority tailCopySetup (tailCleared s) := by
    apply (data_granted_iff _ _ _).mpr
    intro a seen
    rw [copy_setup_data _ state.clearedLive, state.clearedStack] at seen
    have one := List.mem_singleton.mp seen
    subst a
    exact frameRead 51 (by decide)
  have apart : ∀ i < rem, rem ≤ ((tailCopyStart s).regs.get .rsi + BitVec.ofNat 64 i -
      (tailCopyStart s).regs.get .rdi).toNat := by
    rw [state.copyFrom, state.copyDest]
    exact fun i fit => Nat.le_trans (by omega) (entry.separated i fit)
  have copy := copies_granted authority (tailCopyStart s) rem (rem + 1) (Nat.le_refl _) (by omega)
    state.copyLive state.copyDf state.copyCount apart (state.copyFrom.symm ▸ payload)
    (by rw [state.copyDest]; exact fun i fit => write i (by omega))
  have padding : DataGranted authority suffixCode (tailCopied s rem) := by
    apply (data_granted_iff _ _ _).mpr
    intro a seen
    rw [suffix_data _ rem state.copiedLive state.copiedCount, state.copiedStack] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frameRead 51 (by decide)
    · exact read rem short
    · exact write rem short
    · exact read 135 (by decide)
    · exact write 135 (by decide)
    · exact frameWrite 51 (by decide)
    · exact frameWrite 52 (by decide)
  have setupZero : DataGranted authority tailZeroSetup s := by
    apply (data_granted_iff _ _ _).mpr
    intro _ impossible
    exact (List.not_mem_nil impossible).elim
  change DataGranted authority (tailCode rem) s
  simp only [tailCode, data_granted_append, run_append, run_stores, run_copies]
  exact ⟨⟨⟨⟨setupZero, cleared⟩, setup⟩, copy⟩, padding⟩

theorem final_granted {base frame input digest : Val} {code : List Instr} (identified : roundCode = some code)
    (authority : Authority) (s : Cpu) (message : ByteArray)
    (entry : FullBlockEntry base frame input digest message s (message.size / RATE_256))
    (payload : ReadBytes authority input message.size) (frameRead : ReadWords authority frame 62)
    (frameWrite : WriteWords authority frame 62)
    (scratchRead : ReadBytes authority (frame + 200#64) 136)
    (scratchWrite : WriteBytes authority (frame + 200#64) 136)
    (scratchWords : ReadWords authority (frame + 200#64) 17)
    (scratchZero : WriteWords authority (frame + 200#64) 17)
    (constants : ReadWords authority (base + 0x700#64) ROUNDS) :
    DataGranted authority (finalBlockCode code (message.size % RATE_256)) s := by
  obtain ⟨_, _, _, _, _, _, _, _, stages⟩ := run_final identified s message entry
  let guarded := runRoundCode blockGuard s
  have first := guard_granted authority s entry.live (entry.stack.symm ▸ frameRead)
  have inputBytes : ReadBytes authority (guarded.regs.get .rsi) (message.size % RATE_256) := by
    intro i within
    change AllowedData authority ⟨false, (runRoundCode blockGuard s).regs.get .rsi + BitVec.ofNat 64 i, 1⟩
    rw [stages.tailSource, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply payload
    have := Nat.div_add_mod message.size RATE_256
    omega
  have tail := tail_granted authority guarded message stages.tail inputBytes (stages.tailStack.symm ▸ frameRead)
    (stages.tailStack.symm ▸ frameWrite) (stages.tailStack.symm ▸ scratchRead)
    (stages.tailStack.symm ▸ scratchWrite) (stages.tailStack.symm ▸ scratchZero)
  have block := block_granted identified authority (finalPrepared s (message.size % RATE_256)) (finalLane message)
    stages.block (stages.blockSource.symm ▸ scratchWords) (stages.blockStack.symm ▸ frameRead)
    (stages.blockStack.symm ▸ frameWrite) constants
  simp only [finalBlockCode, data_granted_append, run_append]
  exact ⟨⟨first, tail⟩, block⟩

end Crypto.Keccak256.X86_64
