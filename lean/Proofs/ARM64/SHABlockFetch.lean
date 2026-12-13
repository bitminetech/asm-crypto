import Proofs.ARM64.SHABlockBytes
import Proofs.ARM64.ImportedLoadedWords
import Proofs.ARM64.ImportedFetchExecution
import Proofs.ARM64.ImportedCallerEntry
import Proofs.ARM64.ImportedAccess
import Proofs.ARM64.SHAObservedSteps

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (runWords loaded_fetch_of_fetch address_delta)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem image_word_offsets : ∀ i : Fin 240,
    (program 0#64).readWordOff (4 * i.val) = some imageWords[i.val]! := by
  decide +kernel

theorem loaded_image_word (base : BitVec 64) (m : Arm64.Memory)
    (loaded : (program base).CodeLoaded m) (i : Fin 240) :
    m.read32 (base + BitVec.ofNat 64 (4 * i.val)) = imageWords[i.val]! := by
  apply Crypto.ARM64.Imported.loaded_readWord loaded
  change (program 0#64).readWordOff (4 * i.val) = _
  exact image_word_offsets i

set_option maxRecDepth 16384 in
theorem image_fetch (base : BitVec 64) (i : Fin 240) :
    (program base).fetch (base + BitVec.ofNat 64 (4 * i.val)) = Arm64.decode imageWords[i.val]! := by
  have ih := i.isLt
  have bound : 4 * i.val < 2 ^ 64 := by omega
  have pbase : (program base).base = base := rfl
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := by
    simp [Arm64.Program.externAt?, Arm64.Program.hookAtOff?, program, Arm64.Program.ofWords]
  simp only [Arm64.Program.fetch, noHooks, pbase, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have word : (program base).readWordOff (4 * i.val) = some imageWords[i.val]! := image_word_offsets i
  rw [word]
  rfl

def compressionCode : List (BitVec 32) :=
  (imageWords.toList.drop (0x94 / 4)).take ((0x25c - 0x94) / 4)

private inductive CompressionOp where
  | loadBlock
  | loadKey
  | rev32 (r : BitVec 5)
  | mov (d n : BitVec 5)
  | add (d n m : BitVec 5)
  | movKey
  | su0 (d n : BitVec 5)
  | su1 (d n m : BitVec 5)
  | h | h2

private def CompressionOp.instruction : CompressionOp → Arm64.Instr
  | .loadBlock => .simdLdSt1Multi true true 0 4 .x2 false 0 4
  | .loadKey => .simdLdSt1Multi true true 2 1 .x10 true 31 18
  | .rev32 r => .simdTwoRegMisc true true 0 0 r r
  | .mov d n => .simdThreeSame true false 2 n 3 n d
  | .add d n m => .simdThreeSame true false 2 m 16 n d
  | .movKey => .logicalShift .W64 .ORR .x10 .xzr .x4 .LSL 0
  | .su0 d n => .cryptoSha2Reg 2 n d
  | .su1 d n m => .cryptoSha3Reg 6 m n d
  | .h => .cryptoSha3Reg 4 16 1 0
  | .h2 => .cryptoSha3Reg 5 16 17 1

private def CompressionOp.exec (op : CompressionOp) (s : Arm64.State) : Arm64.State :=
  Arm64.execInstWithSvc Arm64.noSyscalls op.instruction s

private def groupOps (g : Nat) : List CompressionOp :=
  [.loadKey, .add 16 (scheduleReg g) 18] ++
    (if g < 12 then [.su0 (scheduleReg g) (scheduleReg (g + 1)),
      .su1 (scheduleReg g) (scheduleReg (g + 2)) (scheduleReg (g + 3))] else []) ++
    [.mov 17 0, .h, .h2]

private def compressionOps : List CompressionOp :=
  [.loadBlock, .rev32 4, .rev32 5, .rev32 6, .rev32 7, .mov 2 0, .mov 3 1, .movKey] ++
  (List.range 16).flatMap groupOps ++ [.add 0 0 2, .add 1 1 3]

theorem compression_code_length : compressionCode.length = 114 := by decide +kernel

private theorem compression_decode :
    compressionCode.mapM Arm64.decode = some (compressionOps.map CompressionOp.instruction) := by
  decide +kernel

private theorem loadRegs_frame (m : Arm64.Memory) (n : Nat) (r : BitVec 5) (a : BitVec 64)
    (s : Arm64.State) :
    let out := Arm64.simdLoadRegs .Q128 m n r a s
    out.mem = s.mem ∧ out.status = s.status ∧ out.pc = s.pc := by
  induction n generalizing r a s with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [Arm64.simdLoadRegs]
    exact ih _ _ _

private theorem status_vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).status = s.status := rfl

private theorem pc_vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).pc = s.pc := rfl

private theorem mem_vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).mem = s.mem := rfl

private theorem mem_xwrite (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by cases r <;> rfl

private def CompressionFrame (s out : Arm64.State) : Prop :=
  s.status = .Running ∧ out.mem = s.mem ∧ out.pc = s.pc + 4#64

private theorem loadBlock_requires_read (s : Arm64.State)
    (running : (CompressionOp.loadBlock.exec s).status = .Running) :
    s.mem.canRead (s.readReg64 .x2) 64 = true := by
  by_contra unavailable
  have fault := Bool.eq_false_iff.mpr unavailable
  simp [CompressionOp.exec, CompressionOp.instruction, Arm64.execInstWithSvc,
    Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ, Arm64.SimdMemSize.bytes, fault,
    Arm64.State.setStatus] at running

private theorem loadKey_requires_read (s : Arm64.State)
    (running : (CompressionOp.loadKey.exec s).status = .Running) :
    s.mem.canRead (s.readReg64 .x10) 16 = true := by
  by_contra unavailable
  have fault := Bool.eq_false_iff.mpr unavailable
  simp [CompressionOp.exec, CompressionOp.instruction, Arm64.execInstWithSvc,
    Arm64.checkRegSPAligned, Arm64.SimdMemSize.ofQ, Arm64.SimdMemSize.bytes, fault,
    Arm64.State.setStatus] at running

private theorem simd_result_frame (s : Arm64.State) (r : BitVec 5)
    (result : Except String (BitVec 128)) (running : (Arm64.applySimdResult s r result).status = .Running) :
    CompressionFrame s (Arm64.applySimdResult s r result) := by
  cases result
  · contradiction
  · exact ⟨running, rfl, rfl⟩

private theorem status_if_running (op : CompressionOp) (s : Arm64.State)
    (running : (op.exec s).status = .Running) : CompressionFrame s (op.exec s) := by
  unfold CompressionFrame
  cases op with
  | loadBlock =>
    have readable := loadBlock_requires_read s running
    have frame := loadRegs_frame s.mem 4 4 (s.readReg64 .x2) s
    simp only [CompressionOp.exec, CompressionOp.instruction, step_block_load _ readable,
      Arm64.State.advancePC, frame.1, frame.2.1, frame.2.2, and_true] at running ⊢
    exact running
  | loadKey =>
    have readable := loadKey_requires_read s running
    simp only [CompressionOp.exec, CompressionOp.instruction, step_key_load _ readable,
      Crypto.ARM64.Imported.status_write_reg64, status_vwrite,
      mem_xwrite, mem_vwrite, Arm64.State.advancePC,
      Crypto.ARM64.Imported.pc_write_reg64, pc_vwrite, and_true] at running ⊢
    exact running
  | su0 d n => exact simd_result_frame s d _ running
  | su1 d n m => exact simd_result_frame s d _ running
  | _ =>
    simp only [CompressionOp.exec, CompressionOp.instruction, step_rev32, step_mov_vec, step_add,
      step_mov_key, step_sha_h, step_sha_h2,
      Crypto.ARM64.Imported.status_write_reg64, status_vwrite,
      mem_xwrite, mem_vwrite, Arm64.State.advancePC,
      Crypto.ARM64.Imported.pc_write_reg64, pc_vwrite, and_true] at running ⊢
    all_goals exact running

private def execute (ops : List CompressionOp) (s : Arm64.State) : Arm64.State :=
  ops.foldl (fun state op => op.exec state) s

private theorem run_words_operations (words : List (BitVec 32)) (ops : List CompressionOp)
    (decode : words.mapM Arm64.decode = some (ops.map CompressionOp.instruction))
    (s : Arm64.State) : runWords words s = some (execute ops s) := by
  rw [Crypto.ARM64.Imported.runWords_decode, decode, Option.map_some]
  clear decode words
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simpa only [Option.some.injEq, execute, List.map_cons, List.foldl_cons,
      Crypto.ARM64.Imported.runDecoded, CompressionOp.exec] using ih (op.exec s)

private theorem execution_running (ops : List CompressionOp) (s : Arm64.State)
    (running : (execute ops s).status = .Running) : s.status = .Running := by
  induction ops generalizing s with
  | nil => exact running
  | cons op rest ih =>
    exact (status_if_running op s (ih (op.exec s) running)).1

private theorem program_eval (base : BitVec 64) (op : CompressionOp) (s : Arm64.State) :
    (program base).evalInst op.instruction s = op.exec s := by
  cases op <;> rfl

private def CompressionOp.dataAccesses (op : CompressionOp) (s : Arm64.State) :
    List Crypto.ARM64.Imported.DataAccess :=
  match op with
  | .loadBlock => [⟨false, s.readReg64 .x2, 64⟩]
  | .loadKey => [⟨false, s.readReg64 .x10, 16⟩]
  | _ => []

private def CompressionOp.observation (op : CompressionOp) (s out : Arm64.State) :
    Crypto.ARM64.Imported.InstructionObservation :=
  ⟨s.pc, out.pc, s.sp, out.sp, op.dataAccesses s⟩

/-- Observed Steps in the compression vocabulary, with each opcode fetched
from the reference image and each data event derived from the actual state. -/
private inductive CompressionTrace (base : BitVec 64) :
    List CompressionOp → Arm64.State → Arm64.State →
      List Crypto.ARM64.Imported.InstructionObservation → Prop where
  | done (s : Arm64.State) : CompressionTrace base [] s s []
  | step {op : CompressionOp} {ops : List CompressionOp} {s next out : Arm64.State} {tail : List _}
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some op.instruction)
      (ran : next = op.exec s)
      (rest : CompressionTrace base ops next out tail) :
      CompressionTrace base (op :: ops) s out (op.observation s next :: tail)

private theorem CompressionTrace.execution {base : BitVec 64} {ops : List CompressionOp}
    {s out : Arm64.State} {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (each : CompressionTrace base ops s out trace) : ObservedExecution base s out := by
  induction each with
  | done s => exact ObservedExecution.refl base s
  | @step op _ s _ _ _ running fetched ran _ ih =>
    rw [ran, ← program_eval base op s] at ih
    obtain ⟨_, events⟩ := ih
    have allowed : localInstruction op.instruction = true := by cases op <;> rfl
    have noReturn : isReturn op.instruction = false := by cases op <;> rfl
    exact ⟨_, .step running fetched allowed noReturn events⟩

private structure PublicState where
  pc : BitVec 64
  sp : BitVec 64
  block : BitVec 64
  pool : BitVec 64
  key : BitVec 64
  deriving DecidableEq

private def publicState (s : Arm64.State) : PublicState :=
  ⟨s.pc, s.sp, s.readReg64 .x2, s.readReg64 .x4, s.readReg64 .x10⟩

private def publicAdvance (s : PublicState) : PublicState := { s with pc := s.pc + 4 }

private def publicStep (op : CompressionOp) (s : PublicState) : PublicState :=
  match op with
  | .movKey => { publicAdvance s with key := s.pool }
  | .loadKey => { publicAdvance s with key := s.key + 16 }
  | _ => publicAdvance s

private theorem public_state_advance (s : Arm64.State) : publicState s.advancePC = publicAdvance (publicState s) := rfl

private theorem public_state_vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128) :
    publicState (s.writeVReg128 r v) = publicState s := rfl

private theorem public_state_key (s : Arm64.State) (k : BitVec 64) :
    publicState (s.writeReg64 .x10 k) = { publicState s with key := k } := rfl

private theorem public_state_loadRegs (m : Arm64.Memory) (n : Nat) (r : BitVec 5) (a : BitVec 64)
    (s : Arm64.State) : publicState (Arm64.simdLoadRegs .Q128 m n r a s) = publicState s := by
  induction n generalizing r a s with
  | zero => rfl
  | succ n ih => rw [Arm64.simdLoadRegs, ih, public_state_vwrite]

private theorem simd_public_state (s : Arm64.State) (r : BitVec 5) (result : Except String (BitVec 128))
    (running : (Arm64.applySimdResult s r result).status = .Running) :
    publicState (Arm64.applySimdResult s r result) = publicAdvance (publicState s) := by
  cases result with
  | error => contradiction
  | ok value =>
    change publicState (s.writeVReg128 r value).advancePC = _
    rw [public_state_advance, public_state_vwrite]

private theorem compression_public_step (op : CompressionOp) (s : Arm64.State)
    (running : (op.exec s).status = .Running) :
    publicState (op.exec s) = publicStep op (publicState s) := by
  cases op with
  | loadBlock =>
    have readable := loadBlock_requires_read s running
    simp only [CompressionOp.exec, CompressionOp.instruction, step_block_load _ readable,
      public_state_advance, public_state_loadRegs, publicStep]
  | loadKey =>
    have readable := loadKey_requires_read s running
    simp only [CompressionOp.exec, CompressionOp.instruction, step_key_load _ readable,
      public_state_advance, public_state_key, public_state_vwrite, publicStep]
    rfl
  | movKey =>
    simp only [CompressionOp.exec, CompressionOp.instruction, step_mov_key,
      public_state_advance, public_state_key, publicStep]
    rfl
  | su0 d n => exact simd_public_state s d _ running
  | su1 d n m => exact simd_public_state s d _ running
  | _ =>
    simp only [CompressionOp.exec, CompressionOp.instruction, step_rev32, step_mov_vec, step_add,
      step_sha_h, step_sha_h2, public_state_advance, public_state_vwrite, publicStep]

private def publicObservation (op : CompressionOp) (s : PublicState) :
    Crypto.ARM64.Imported.InstructionObservation :=
  let out := publicStep op s
  ⟨s.pc, out.pc, s.sp, out.sp, match op with
    | .loadBlock => [⟨false, s.block, 64⟩]
    | .loadKey => [⟨false, s.key, 16⟩]
    | _ => []⟩

private theorem observation_eq_public (op : CompressionOp) (s : Arm64.State)
    (running : (op.exec s).status = .Running) :
    op.observation s (op.exec s) = publicObservation op (publicState s) := by
  have pc := congrArg PublicState.pc (compression_public_step op s running)
  have sp := congrArg PublicState.sp (compression_public_step op s running)
  change (op.exec s).pc = _ at pc
  change (op.exec s).sp = _ at sp
  unfold CompressionOp.observation publicObservation
  rw [pc, sp]
  cases op <;> rfl

private def publicTrace : List CompressionOp → PublicState → List Crypto.ARM64.Imported.InstructionObservation
  | [], _ => []
  | op :: rest, state => publicObservation op state :: publicTrace rest (publicStep op state)

private theorem CompressionTrace.before_running {base : BitVec 64} {ops : List CompressionOp}
    {s out : Arm64.State} {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (each : CompressionTrace base ops s out trace) (final : out.status = .Running) : s.status = .Running := by
  cases each with
  | done => exact final
  | step running => exact running

private theorem CompressionTrace.public_trace {base : BitVec 64} {ops : List CompressionOp}
    {s out : Arm64.State} {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (each : CompressionTrace base ops s out trace) (final : out.status = .Running) :
    trace = publicTrace ops (publicState s) := by
  induction each with
  | done => rfl
  | @step op ops s next out tail running fetched ran rest ih =>
    subst next
    have nr := rest.before_running final
    simp only [publicTrace, observation_eq_public _ _ nr, ih final, compression_public_step _ _ nr]

private def CompressionOp.destinations : CompressionOp → List (BitVec 5)
  | .loadBlock => [4, 5, 6, 7]
  | .loadKey => [18]
  | .rev32 r => [r]
  | .mov d _ | .add d _ _ | .su0 d _ | .su1 d _ _ => [d]
  | .movKey => []
  | .h => [0]
  | .h2 => [1]

private def CompressionOp.callerSaved (op : CompressionOp) : Prop :=
  ∀ r ∈ op.destinations, r.toNat < 8 ∨ 16 ≤ r.toNat

private instance (op : CompressionOp) : Decidable op.callerSaved :=
  inferInstanceAs (Decidable (∀ r ∈ op.destinations, r.toNat < 8 ∨ 16 ≤ r.toNat))

set_option maxRecDepth 16384 in
private theorem compression_caller_saved : ∀ op ∈ compressionOps, op.callerSaved := by
  decide +kernel

private theorem CompressionTrace.preserves {α : Type} {base : BitVec 64}
    {ops : List CompressionOp} {s out : Arm64.State} {observations : List Crypto.ARM64.Imported.InstructionObservation}
    (ran : CompressionTrace base ops s out observations) (running : out.status = .Running)
    (project : Arm64.State → α)
    (advance : ∀ v, project v.advancePC = project v)
    (xwrite : ∀ v word, project (v.writeReg64 .x10 word) = project v)
    (vwrite : ∀ v r word, r.toNat < 8 ∨ 16 ≤ r.toNat → project (v.writeVReg128 r word) = project v)
    (scratch : ∀ op ∈ ops, op.callerSaved) :
    project out = project s := by
  have loadRegs (mem : Arm64.Memory) (n : Nat) (rd : BitVec 5) (addr : BitVec 64) (v : Arm64.State)
      (safe : ∀ j < n, (rd + BitVec.ofNat 5 j).toNat < 8 ∨ 16 ≤ (rd + BitVec.ofNat 5 j).toNat) :
      project (Arm64.simdLoadRegs .Q128 mem n rd addr v) = project v := by
    induction n generalizing rd addr v with
    | zero => rfl
    | succ n ih =>
      rw [Arm64.simdLoadRegs, ih, vwrite]
      · simpa using safe 0 (by omega)
      · intro j hj
        rw [BitVec.add_assoc, BitVec.add_comm (1#5), ← BitVec.ofNat_add]
        exact safe (j+1) (by omega)
  have simdResult (v : Arm64.State) (rd : BitVec 5) (result : Except String (BitVec 128))
      (valid : (Arm64.applySimdResult v rd result).status = .Running)
      (safe : rd.toNat < 8 ∨ 16 ≤ rd.toNat) :
      project (Arm64.applySimdResult v rd result) = project v := by
    cases result with
    | error => contradiction
    | ok value =>
      change project (v.writeVReg128 rd value).advancePC = _
      rw [advance, vwrite _ _ _ safe]
  induction ran with
  | done => rfl
  | @step op ops v next out tail before fetched transition rest ih =>
    subst next
    rw [ih running (fun p member => scratch p (List.mem_cons_of_mem _ member))]
    have after := rest.before_running running
    have here := scratch op (by simp)
    cases op with
    | loadBlock =>
      have readable := loadBlock_requires_read v after
      have safe (j : Nat) (hj : j < 4) : (4#5 + BitVec.ofNat 5 j).toNat < 8 ∨
          16 ≤ (4#5 + BitVec.ofNat 5 j).toNat := by
        left
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        change (4 + j % 32) % 32 < 8
        omega
      simp only [CompressionOp.exec, CompressionOp.instruction, step_block_load _ readable, advance]
      exact loadRegs _ 4 4 _ _ safe
    | loadKey =>
      have readable := loadKey_requires_read v after
      simp only [CompressionOp.exec, CompressionOp.instruction, step_key_load _ readable,
        advance, xwrite, vwrite _ 18 _ (by decide)]
    | su0 d n => exact simdResult v d _ after (here d (by simp [CompressionOp.destinations]))
    | su1 d n m => exact simdResult v d _ after (here d (by simp [CompressionOp.destinations]))
    | _ =>
      simp only [CompressionOp.exec, CompressionOp.instruction, step_rev32, step_mov_vec, step_add,
        step_mov_key, step_sha_h, step_sha_h2, advance, xwrite]
      all_goals exact vwrite _ _ _ (here _ (by simp [CompressionOp.destinations]))

private theorem execute_loaded (base : BitVec 64) (ops : List CompressionOp) (words : List (BitVec 32))
    (s : Arm64.State) (offset : Nat)
    (loaded : (program base).CodeLoaded s.mem)
    (location : s.pc = base + BitVec.ofNat 64 (4 * offset))
    (bound : offset + words.length ≤ 240)
    (identity : ∀ (i : Nat) (valid : i < words.length), words[i] = imageWords[offset + i]!)
    (decoded : words.mapM Arm64.decode = some (ops.map CompressionOp.instruction))
    (running : (execute ops s).status = .Running) :
    ∃ trace, CompressionTrace base ops s (execute ops s) trace ∧
      (execute ops s).pc = base + BitVec.ofNat 64 (4 * (offset + words.length)) := by
  induction words generalizing s offset ops with
  | nil =>
    cases ops with
    | nil => exact ⟨[], .done s, by simpa using location⟩
    | cons op rest => simp at decoded
  | cons word rest ih =>
    cases h : Arm64.decode word with
    | none => simp [h] at decoded
    | some inst =>
      cases tail : rest.mapM Arm64.decode with
      | none => simp [h, tail] at decoded
      | some instructions =>
        cases ops with
        | nil => simp [h, tail] at decoded
        | cons op ops =>
          simp only [List.mapM_cons, h, tail, List.map_cons] at decoded
          obtain ⟨rfl, rfl⟩ := decoded
          let next := op.exec s
          have nextRunning : next.status = .Running := execution_running ops next running
          have frame := status_if_running op s nextRunning
          have nextLoaded : (program base).CodeLoaded next.mem := by
            rw [show next.mem = s.mem from frame.2.1]
            exact loaded
          have nextPC : next.pc = base + BitVec.ofNat 64 (4 * (offset + 1)) := by
            rw [show next.pc = s.pc + 4 from frame.2.2, location, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
            rfl
          have headIdent : word = imageWords[offset]! := by simpa using identity 0 (by simp)
          have fetch : (program base).fetch s.pc = some op.instruction := by
            rw [location, image_fetch base ⟨offset, by simp only [List.length_cons] at bound; omega⟩,
              ← headIdent]
            exact h
          have nextIdentity (i : Nat) (valid : i < rest.length) :
              rest[i] = imageWords[offset + 1 + i]! := by
            simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 i] using
              identity (i + 1) (by simp only [List.length_cons]; omega)
          obtain ⟨trace, steps, exitPC⟩ := ih ops next (offset + 1) nextLoaded nextPC
            (by simp only [List.length_cons] at bound; omega) nextIdentity tail running
          refine ⟨op.observation s next :: trace, .step frame.1 (loaded_fetch_of_fetch loaded fetch)
            rfl steps, ?_⟩
          simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using exitPC

def ObservedCompression (base : BitVec 64) (s out : Arm64.State)
    (trace : List Crypto.ARM64.Imported.InstructionObservation) : Prop :=
  CompressionTrace base compressionOps s out trace

theorem ObservedCompression.steps {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (observed : ObservedCompression base s out trace) : Arm64.Steps (program base) s out :=
  (CompressionTrace.execution observed).erase

theorem ObservedCompression.execution {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (observed : ObservedCompression base s out trace) : ObservedExecution base s out :=
  CompressionTrace.execution observed

theorem ObservedCompression.keeps_gpr {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (actual : ObservedCompression base s out trace) (running : out.status = .Running)
    (r : Arm64.Reg) (nonScratch : r ≠ .x10) :
    out.readReg64 r = s.readReg64 r := by
  apply CompressionTrace.preserves (project := fun v => v.readReg64 r) actual running
  · intro v; rfl
  · intro v word
    cases r with
    | sp | xzr => rfl
    | gpr index =>
      have different : index ≠ 10#5 := by
        intro fail
        exact nonScratch (congrArg Arm64.Reg.gpr fail)
      simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
        Arm64.RegFile.write, different]
  · intros; rfl
  · exact compression_caller_saved

theorem ObservedCompression.keeps_fp_status {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (actual : ObservedCompression base s out trace) (running : out.status = .Running) :
    out.fpsr = s.fpsr := by
  exact CompressionTrace.preserves actual running Arm64.State.fpsr
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) compression_caller_saved

/-- All 128 bits of each AAPCS64 preserved vector register are unchanged. -/
def PreservedVectors (s out : Arm64.State) : Prop :=
  ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 → out.readVReg128 r = s.readVReg128 r

theorem PreservedVectors.trans {s mid out : Arm64.State}
    (after : PreservedVectors mid out) (before : PreservedVectors s mid) :
    PreservedVectors s out := fun r lo hi => (after r lo hi).trans (before r lo hi)

theorem keep_vectors_vwrite (s : Arm64.State) (r : BitVec 5) (v : BitVec 128)
    (scratch : r.toNat < 8 ∨ 16 ≤ r.toNat) : PreservedVectors s (s.writeVReg128 r v) := by
  intro p lo hi
  have diff : p ≠ r := by
    intro e
    subst r
    omega
  simp [Arm64.State.readVReg128, Arm64.State.writeVReg128, Arm64.VRegFile.read,
    Arm64.VRegFile.write, diff]

theorem ObservedCompression.keeps_d8_d15 {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (actual : ObservedCompression base s out trace) (running : out.status = .Running)
    : PreservedVectors s out := by
  intro r lo hi
  refine CompressionTrace.preserves actual running (fun v => v.readVReg128 r)
    (fun _ => rfl) (fun _ _ => rfl) ?_ compression_caller_saved
  exact fun v d word scratch => keep_vectors_vwrite v d word scratch r lo hi

theorem ObservedCompression.keeps_thread_pointer {base : BitVec 64} {s out : Arm64.State}
    {trace : List Crypto.ARM64.Imported.InstructionObservation}
    (actual : ObservedCompression base s out trace) (running : out.status = .Running) :
    out.tpidrEl0 = s.tpidrEl0 :=
  CompressionTrace.preserves actual running Arm64.State.tpidrEl0
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) compression_caller_saved

set_option maxRecDepth 16384 in
theorem compression_fetched_trace (base : BitVec 64) (s out : Arm64.State)
    (loaded : (program base).CodeLoaded s.mem)
    (location : s.pc = base + 0x94)
    (ran : runWords compressionCode s = some out)
    (running : out.status = .Running) :
    ∃ trace, ObservedCompression base s out trace ∧ out.pc = base + 0x25c := by
  have wordRun := run_words_operations compressionCode compressionOps compression_decode s
  have result : out = execute compressionOps s := Option.some.inj (ran.symm.trans wordRun)
  subst out
  have identity (i : Nat) (valid : i < compressionCode.length) :
      compressionCode[i] = imageWords[37 + i]! := by
    have inside : 37 + i < imageWords.size := by
      rw [compression_code_length] at valid
      change 37 + i < 240
      omega
    simp only [compressionCode, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    exact (getElem!_pos imageWords (37 + i) inside).symm
  obtain ⟨trace, fetched, pc⟩ := execute_loaded base compressionOps compressionCode s 37 loaded location
    (by rw [compression_code_length]; decide) identity compression_decode running
  refine ⟨trace, fetched, ?_⟩
  simpa only [compression_code_length] using pc

theorem compression_fetched_steps (base : BitVec 64) (s out : Arm64.State)
    (loaded : (program base).CodeLoaded s.mem)
    (location : s.pc = base + 0x94)
    (ran : runWords compressionCode s = some out)
    (running : out.status = .Running) :
    Arm64.Steps (program base) s out ∧ out.pc = base + 0x25c := by
  obtain ⟨trace, actual, pc⟩ := compression_fetched_trace base s out loaded location ran running
  exact ⟨actual.steps, pc⟩

private theorem public_trace_ignores_initial_key (s : PublicState) (k : BitVec 64) :
    publicTrace compressionOps { s with key := k } = publicTrace compressionOps s := by
  simp only [compressionOps, List.cons_append, publicTrace, publicObservation, publicStep, publicAdvance]

/-- Reads, instruction pointers, and stack pointers agree for completed
compression runs when their code, block, pool, and stack locations agree.
The initial contents of memory, flags, and registers can differ. -/
theorem compression_trace_noninterference {base : BitVec 64} {s t out other : Arm64.State}
    {trace otherTrace : List Crypto.ARM64.Imported.InstructionObservation}
    (executed : ObservedCompression base s out trace)
    (executedOther : ObservedCompression base t other otherTrace)
    (running : out.status = .Running) (runningOther : other.status = .Running)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (block : s.readReg64 .x2 = t.readReg64 .x2)
    (pool : s.readReg64 .x4 = t.readReg64 .x4) : trace = otherTrace := by
  rw [CompressionTrace.public_trace executed running, CompressionTrace.public_trace executedOther runningOther]
  have keyOnly : publicState t = { publicState s with key := t.readReg64 .x10 } := by
    simp only [publicState, pc, sp, block, pool]
  rw [keyOnly]
  exact (public_trace_ignores_initial_key (publicState s) (t.readReg64 .x10)).symm

private theorem CompressionTrace.exact_events {base ops s out trace}
    (ran : CompressionTrace base ops s out trace) :
    ObservedSteps base s out (List.zipWith Event.mk (ops.map CompressionOp.instruction) trace) false := by
  induction ran with
  | done => exact .done _
  | @step op ops s next out tail running fetched eval rest ih =>
    have allowed : localInstruction op.instruction = true := by cases op <;> rfl
    have noReturn : isReturn op.instruction = false := by cases op <;> rfl
    rw [eval, ← program_eval base op s] at ih
    have event : Event.mk op.instruction (op.observation s next) = observe base s op.instruction := by
      unfold CompressionOp.observation observe
      rw [eval,program_eval]
      cases op <;> rfl
    simp only [List.map_cons,List.zipWith_cons_cons,event]
    exact .step running fetched allowed noReturn ih

theorem compression_paired {base : BitVec 64} {s t out other : Arm64.State}
    {trace otherTrace : List Crypto.ARM64.Imported.InstructionObservation}
    (executed : ObservedCompression base s out trace)
    (executedOther : ObservedCompression base t other otherTrace)
    (running : out.status = .Running) (runningOther : other.status = .Running)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (block : s.readReg64 .x2 = t.readReg64 .x2)
    (pool : s.readReg64 .x4 = t.readReg64 .x4) :
    PairedExecution base s t out other := by
  obtain rfl := compression_trace_noninterference executed executedOther running runningOther pc sp block pool
  exact ⟨_,CompressionTrace.exact_events executed,CompressionTrace.exact_events executedOther⟩

set_option maxRecDepth 16384 in
theorem loaded_region_readable (m : Arm64.Memory) (base : BitVec 64)
    (loaded : (program base).CodeLoaded m) (offset count : Nat) (bound : offset + count ≤ 960) :
    m.canRead (base + BitVec.ofNat 64 offset) count = true := by
  obtain ⟨_, _, fixed⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp loaded
  apply Crypto.ARM64.Imported.caller_read_of_bytes
  intro j hj
  have within : offset + j < (program base).code.length := by
    change offset + j < 960
    omega
  obtain ⟨_, perm, fresh⟩ := fixed _ within
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change m.canRead ((program base).base + BitVec.ofNat 64 (offset + j)) 1 = true
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, perm, fresh,
    Arm64.Perm.rx]

open EthLib.Cryptography.Hash.Sha256
open Crypto.ARM64.Imported (memoryBlock)

private theorem constants_match : ∀ i : Fin 64,
    imageWords[168 + i.val]! = (EthLib.Cryptography.Hash.Sha256.K[i.val]!).toBitVec := by
  decide +kernel

private theorem loaded_key (base : BitVec 64) (m : Arm64.Memory)
    (loaded : (program base).CodeLoaded m) (j : Nat) (bound : j < 16) :
    m.readSimdSized .Q128 (base + 0x2a0 + BitVec.ofNat 64 (16 * j)) = constantGroup j := by
  have key (k : Nat) (small : k < 4) :
      m.read32 (base + 0x2a0 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (4 * k)) =
        (EthLib.Cryptography.Hash.Sha256.K[4 * j + k]!).toBitVec := by
    have inside : 4 * j + k < 64 := by omega
    let slot : Fin 64 := ⟨4 * j + k, inside⟩
    have address : base + 0x2a0 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 (4 * k) =
        base + BitVec.ofNat 64 (4 * (168 + slot.val)) := by
      have arith : 4 * (168 + slot.val) = 672 + 16 * j + 4 * k := by dsimp [slot]; omega
      rw [arith, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
      rfl
    rw [address]
    exact (loaded_image_word base m loaded ⟨168 + slot.val, by omega⟩).trans (constants_match slot)
  have k0 := key 0 (by decide)
  have k1 := key 1 (by decide)
  have k2 := key 2 (by decide)
  have k3 := key 3 (by decide)
  change m.read32 ((base + 0x2a0 + BitVec.ofNat 64 (16 * j)) + 0#64) = _ at k0
  change m.read32 ((base + 0x2a0 + BitVec.ofNat 64 (16 * j)) + 4) = _ at k1
  change m.read32 ((base + 0x2a0 + BitVec.ofNat 64 (16 * j)) + 8) = _ at k2
  change m.read32 ((base + 0x2a0 + BitVec.ofNat 64 (16 * j)) + 12) = _ at k3
  rw [BitVec.add_zero, Nat.add_zero] at k0
  rw [read_quad_as_words, k0, k1, k2, k3]
  rfl

/-- The loaded SHA instructions compress the 64 bytes at X2. The constants
come from the read-only image, with X4 addressing the pool at offset 0x2a0. -/
theorem compression_steps_observed (base : BitVec 64) (s : Arm64.State) (initial : Spec.State)
    (loaded : (program base).CodeLoaded s.mem)
    (location : s.pc = base + 0x94)
    (status : s.status = .Running)
    (key : s.readReg64 .x4 = base + 0x2a0)
    (readable : s.mem.canRead (s.readReg64 .x2) 64 = true)
    (working : (s.readVReg128 0, s.readVReg128 1) = pack initial.words) :
    ∃ out trace, ObservedCompression base s out trace ∧ out.pc = base + 0x25c ∧
      out.status = .Running ∧ out.mem = s.mem ∧
      (out.readVReg128 0, out.readVReg128 1) =
        pack (Spec.compression (memoryBlock s.mem (s.readReg64 .x2)) initial).words := by
  have kr (j : Nat) (bound : j < 16) :
      s.mem.canRead (s.readReg64 .x4 + BitVec.ofNat 64 (16 * j)) 16 = true := by
    rw [key]
    have addr : base + 0x2a0 + BitVec.ofNat 64 (16 * j) =
        base + BitVec.ofNat 64 (672 + 16 * j) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    rw [addr]
    exact loaded_region_readable s.mem base loaded (672 + 16 * j) 16 (by omega)
  have kc (j : Nat) (bound : j < 16) :
      s.mem.readSimdSized .Q128 (s.readReg64 .x4 + BitVec.ofNat 64 (16 * j)) = constantGroup j := by
    rw [key]
    exact loaded_key base s.mem loaded j bound
  obtain ⟨out, ran, mem, finalStatus, digest⟩ := compression_words s _ initial working readable
    (memory_block_group s.mem (s.readReg64 .x2)) kr kc
  have running := finalStatus.trans status
  obtain ⟨trace, observed, pc⟩ := compression_fetched_trace base s out loaded location ran running
  exact ⟨out, trace, observed, pc, running, mem, digest⟩

theorem compression_steps (base : BitVec 64) (s : Arm64.State) (initial : Spec.State)
    (loaded : (program base).CodeLoaded s.mem)
    (location : s.pc = base + 0x94)
    (status : s.status = .Running)
    (key : s.readReg64 .x4 = base + 0x2a0)
    (readable : s.mem.canRead (s.readReg64 .x2) 64 = true)
    (working : (s.readVReg128 0, s.readVReg128 1) = pack initial.words) :
    ∃ out, Arm64.Steps (program base) s out ∧ out.pc = base + 0x25c ∧
      out.status = .Running ∧ out.mem = s.mem ∧
      (out.readVReg128 0, out.readVReg128 1) =
        pack (Spec.compression (memoryBlock s.mem (s.readReg64 .x2)) initial).words := by
  obtain ⟨out, trace, observed, pc, running, mem, digest⟩ :=
    compression_steps_observed base s initial loaded location status key readable working
  exact ⟨out, observed.steps, pc, running, mem, digest⟩

end Crypto.ARM64.SHA
