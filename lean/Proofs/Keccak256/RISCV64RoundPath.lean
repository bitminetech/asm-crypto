import Proofs.Keccak256.RISCV64RoundTrace
import Proofs.ARM64.ImportedFetchMemory

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open Crypto.ARM64.Imported (allPerm_true_iff canRead_write64 canWrite_write64)
open EthLib.Cryptography.Hash.Keccak (ROUNDS RC)

def roundSites : Option (List (Nat × Op)) :=
  decoded.map (List.filter fun (i, _) => 0xc0 ≤ i && i < 0x528)

def sequentialSites : Nat → List (Nat × Op) → Bool
  | _, [] => true
  | cursor, (off, i) :: rest => decide (cursor = off ∧ off % 2 = 0 ∧ off + i.width ≤ codeBytes) &&
      i.linear && sequentialSites (off + i.width) rest

theorem round_sites_code : roundSites.map (List.map Prod.snd) = roundCode := by
  unfold roundSites roundCode
  cases decoded <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 55000000 in
theorem round_sites_checked :
    (roundSites.map (fun sites => sequentialSites 0xc0 sites &&
      sites.all (fun site => decide (decodeAt site.1 = some site.2)))).getD false = true := by
  decide +kernel

structure RoundGrants (base frame table : Addr) (cpu : CPU) : Prop where
  code : loaded base cpu
  codeOutside : ∀ i < byteLength instructions, OutsideFrameWords frame (base + BitVec.ofNat 64 i)
  pcAligned : base.toNat % 2 = 0
  exec : cpu.mem.canExec base codeBytes = true
  read : ∀ i < 50, (Access.read (wordAddress frame i) .double).permitted cpu.mem = true
  write : ∀ i < 50, (Access.write (wordAddress frame i) .double).permitted cpu.mem = true
  constantRead : (Access.read table .double).permitted cpu.mem = true

private theorem fetch_grant {base frame table : Addr} {cpu : CPU} (safe : RoundGrants base frame table cpu)
    {offset : Nat} {op : Op} (pc : cpu.pc = base + BitVec.ofNat 64 offset)
    (even : offset % 2 = 0) (fits : offset + op.width ≤ codeBytes) :
    (Access.fetch cpu.pc op.width).permitted cpu.mem = true := by
  have range : codeBytes < 2^64 := by decide
  have small : offset < 2^64 := by omega
  have aligned : cpu.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    have align := safe.pcAligned
    omega
  have execute : cpu.mem.canExec cpu.pc op.width = true := by
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro i hi
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ (·.x) _ _).mp safe.exec _ (by omega)
  simp [Access.permitted, aligned, execute]

private theorem round_grant {base frame table : Addr} {cpu : CPU} {rc : UInt64}
    (safe : RoundGrants base frame table cpu) (entry : RoundTable cpu frame table rc)
    {op : Op} {command : Assignment} (recognized : roundInstruction op = some command)
    (fetchable : (Access.fetch cpu.pc op.width).permitted cpu.mem = true) :
    (op.observations cpu).all (allowed cpu) = true := by
  cases op with
  | xorImmediate => simpa [Op.observations, allowed, Op.width] using fetchable
  | core inst =>
    cases inst with
    | sub | lui | jal => simp [roundInstruction] at recognized
    | scalar i =>
      rcases i with ⟨operation, width⟩
      have fetch : (Access.fetch cpu.pc width).permitted cpu.mem = true := fetchable
      cases operation with
      | load w dst r off =>
        cases w <;> try (simp [roundInstruction] at recognized)
        by_cases onStack : r = 2#5
        · subst r
          cases accepted : stackWord off with
          | none => simp [roundInstruction, stack, accepted] at recognized
          | some slot =>
            obtain ⟨fit, atSlot⟩ := stackWord_offset accepted
            simpa [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, allowed,
              fetch, entry.stack, ← atSlot, wordAddress] using safe.read slot fit
        · by_cases onTable : r = 17#5 ∧ off = 0#64
          · rcases onTable with ⟨rfl, rfl⟩
            simpa [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses,
              allowed, fetch, entry.pointerAt] using safe.constantRead
          · simp [roundInstruction, onStack, onTable] at recognized
      | store w r src off =>
        cases w <;> try (simp [roundInstruction] at recognized)
        by_cases onStack : src = 2#5
        · subst src
          cases accepted : stackWord off with
          | none => simp [roundInstruction, stack, accepted] at recognized
          | some slot =>
            obtain ⟨fit, atSlot⟩ := stackWord_offset accepted
            simpa [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, allowed,
              fetch, entry.stack, ← atSlot, wordAddress] using safe.write slot fit
        · simp [roundInstruction, onStack] at recognized
      | _ =>
        simp [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, allowed, fetch]

private theorem round_preserves_grant (cpu : CPU) (op : Op) {command : Assignment}
    (recognized : roundInstruction op = some command) (a : Access)
    (before : a.permitted cpu.mem = true) : a.permitted (op.step cpu).mem = true := by
  cases op with
  | xorImmediate => exact before
  | core inst =>
    cases inst with
    | sub | lui | jal => exact before
    | scalar i =>
      rcases i with ⟨operation, width⟩
      cases operation with
      | store w r src off =>
        cases w <;> try (simp [roundInstruction] at recognized)
        let addr := cpu.reg src + off
        let val := cpu.reg r
        change a.permitted (cpu.mem.write64 addr val) = true
        cases a with
        | fetch p n =>
          have same : (cpu.mem.write64 addr val).canExec p n = cpu.mem.canExec p n := by
            unfold Arm64.Memory.canExec
            simp [Arm64.Memory.write64]
          simpa only [Access.permitted, same] using before
        | read p w =>
          simp only [Access.permitted, Bool.and_eq_true] at before ⊢
          exact ⟨before.1, canRead_write64 _ _ _ _ _ before.2⟩
        | write p w => simpa only [Access.permitted, canWrite_write64] using before
      | branch _ _ _ _ => simp [roundInstruction] at recognized
      | _ => exact before

private theorem RoundGrants.next {base frame table : Addr} {cpu : CPU} {rc : UInt64}
    (safe : RoundGrants base frame table cpu) (entry : RoundTable cpu frame table rc)
    {operation : Op} {command : Assignment} (recognized : roundInstruction operation = some command) :
    RoundGrants base frame table (operation.step cpu) := by
  have position := safe.codeOutside
  have kept : loaded base (operation.step cpu) := by
    intro i within
    have memory := memory_outside_stack cpu operation command recognized (base + BitVec.ofNat 64 i)
      (by rw [entry.stack]; exact position i within)
    have read := Crypto.ARM64.Imported.read8_of_cell (base + BitVec.ofNat 64 i) memory
    exact (congrArg UInt8.ofBitVec read).trans (safe.code i within)
  have exec := round_preserves_grant cpu operation recognized (.fetch base codeBytes)
    (by simp [Access.permitted, safe.pcAligned, safe.exec])
  simp only [Access.permitted, safe.pcAligned, beq_self_eq_true, Bool.true_and] at exec
  exact ⟨kept, position, safe.pcAligned, exec,
    fun i hi => round_preserves_grant cpu operation recognized _ (safe.read i hi),
    fun i hi => round_preserves_grant cpu operation recognized _ (safe.write i hi),
    round_preserves_grant cpu operation recognized _ safe.constantRead⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem sequential_round_path {base frame table : Addr} {cpu : CPU} {rc : UInt64}
    {sites : List (Nat × Op)} {cursor : Nat} {commands : List Assignment}
    (safe : RoundGrants base frame table cpu) (entry : RoundTable cpu frame table rc)
    (pc : cpu.pc = base + BitVec.ofNat 64 cursor)
    (ordered : sequentialSites cursor sites = true)
    (decoded : sites.all (fun site => decide (decodeAt site.1 = some site.2)) = true)
    (translated : (sites.map Prod.snd).mapM roundInstruction = some commands)
    (pointers : commands.all keepsRoundPointers = true) :
    PhasePath base cpu sites := by
  induction sites generalizing cpu cursor commands with
  | nil => exact .nil _
  | cons site tail ih =>
    rcases site with ⟨offset, op⟩
    simp only [sequentialSites, Bool.and_eq_true, decide_eq_true_eq] at ordered
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at decoded
    cases recognized : roundInstruction op with
    | none => simp [List.mapM_cons, recognized] at translated
    | some command =>
      cases rest : (tail.map Prod.snd).mapM roundInstruction with
      | none => simp [List.mapM_cons, recognized, rest] at translated
      | some later =>
        have shape : command :: later = commands := by
          simpa [List.mapM_cons, recognized, rest, pure] using translated
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers
        have here : cpu.pc = base + BitVec.ofNat 64 offset := by rw [pc, ordered.1.1.1]
        have fits : offset < 2^64 := by
          have h := ordered.1.1.2.2
          have : codeBytes < 2^64 := by decide
          omega
        have nextPC : (op.step cpu).pc = base + BitVec.ofNat 64 (offset + op.width) := by
          rw [op.linear_pc ordered.1.2 cpu, here, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact .step safe.code here fits decoded.1
          (round_grant safe entry recognized (fetch_grant safe here ordered.1.1.2.1 ordered.1.1.2.2))
          (ih (safe.next entry recognized) (entry.after_instruction recognized pointers.1)
            nextPC ordered.2 decoded.2 rest pointers.2)

set_option maxRecDepth 8192 in
theorem native_round_execution {base frame table : Addr} {cpu : CPU} {code : List Op}
    (identified : roundCode = some code) (i : Fin ROUNDS) (entry : RoundTable cpu frame table RC[i])
    (pc : cpu.pc = base + 0xc0#64) (safe : RoundGrants base frame table cpu) :
    ∃ events, Execution base cpu code events (runRoundCode code cpu) := by
  cases parsed : roundSites with
  | none => rw [← round_sites_code, parsed] at identified; cases identified
  | some sites =>
    have asCode : sites.map Prod.snd = code := by
      rw [← round_sites_code, parsed] at identified
      exact Option.some.inj identified
    have checked := round_sites_checked
    rw [parsed] at checked
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true] at checked
    obtain ⟨commands, result, _⟩ := round_computes (readWord frame cpu) i
    have stable := checkedRoundPointers
    rw [result] at stable
    have translated : (sites.map Prod.snd).mapM roundInstruction = some commands := by
      simpa [asCode, roundProgram, identified] using result
    have executed := sequential_round_path safe entry pc checked.1 checked.2 translated stable
    simpa only [asCode] using executed.execute

end Crypto.Keccak256.RISCV64
