import Proofs.P256ModMul.RISCVSerial
import Proofs.ModularAdd.RISCVAccess
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op DataGrants execute dataGrants_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)

private abbrev lift := Crypto.AES128CTR.RISCV64.Op.core

private theorem core_data (ops : List Op) (s : CPU) :
    Crypto.AES128CTR.RISCV64.DataGrants (ops.map lift) s ↔ DataGrants ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, DataGrants, Crypto.AES128CTR.RISCV64.DataGrants,
      Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, ih]

private theorem phase_grants {s : CPU} {extent : Nat} {rs ws : List Reg} {ops : List Op}
    (windows : SizedWindows extent rs ws s) (test : sizedPhaseChecked extent rs ws (ops.map lift) = true) :
    DataGrants ops s := (core_data ops s).mp (sized_phase_grants windows test)

private theorem permitted_after (ops : List Op) (s : CPU) (a : Access) (allowed : a.permitted s.mem = true) :
    a.permitted (execute ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact allowed
  | cons op tail ih =>
    exact ih (op.step s) (Crypto.AES128CTR.RISCV64.Op.permitted_after (.core op) s a allowed)

private theorem same_register (ops : List Op) (s : CPU) (r : Reg)
    (stays : ops.all (fun op => !(op.target == some r)) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at stays
    exact (ih (op.step s) stays.2).trans (op.keeps_register s r stays.1)

structure CallGrants (s : CPU) : Prop where
  left : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 11 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  table : ∀ off, off % 8 = 0 → off + 8 ≤ 40 → (Access.read (s.reg 13 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  result : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.write (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  stackRead : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true
  stackWrite : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.write (savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true

private def saves : List Op := stackSaves.tail

private theorem shape_saves : stackSaves = [allocate] ++ saves := by decide +kernel

private theorem allocate_frame (s : CPU) : (allocate.step s).reg 2 = savedStack s ∧ (allocate.step s).mem = s.mem := by
  simp [allocate, savedStack, Crypto.X25519.Add.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.sub_eq_add_neg]

theorem save_grants (s : CPU)
    (write : ∀ off, off % 8 = 0 → off + 8 ≤ 32 →
      (Access.write (savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true) :
    DataGrants stackSaves s := by
  have setup := allocate_frame s
  have writes : SizedWindows 32 [] [2] (allocate.step s) := by
    constructor
    · simp
    · intro r member off multiple fits
      have same : r = 2 := by simpa using member
      subst r
      rw [setup.1, setup.2]
      exact write off multiple fits
  have push := phase_grants writes (ops := saves) (by decide +kernel)
  rw [shape_saves, dataGrants_append]
  exact ⟨⟨rfl, trivial⟩, push⟩

private theorem entry_grants (s : CPU) (call : CallGrants s) : DataGrants entry s := by
  obtain ⟨_, _, _, regs⟩ := stack_effect s
  have load : SizedWindows 32 [11] [] (execute stackSaves s) := by
    constructor
    · intro r member off mult fits
      have same : r = 11 := by simpa using member
      subst r
      rw [regs 11 (by decide)]
      exact permitted_after stackSaves s _ (call.left off mult fits)
    · simp
  have partition : entry = stackSaves ++ loadInputs := by decide +kernel
  rw [partition, dataGrants_append]
  exact ⟨save_grants s call.stackWrite, phase_grants load (by decide +kernel)⟩

structure RoundGrants (s : CPU) : Prop where
  right : ∀ off, off % 8 = 0 → off + 8 ≤ 32 → (Access.read (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true
  constants : SizedWindows 40 [13] [] s

private theorem round_permissions (s : CPU) (off : Addr) (r : Reg) (known : r = 12 ∨ r = 13) :
    (execute (round off) s).reg r = s.reg r := by
  have shape (reg : Reg) : ((round off).all (fun op => !(op.target == some reg))) =
      (round 0).all (fun op => !(op.target == some reg)) := rfl
  apply same_register
  rw [shape]
  rcases known with rfl | rfl <;> decide +kernel

private theorem digit_grant (s : CPU) (off : Addr)
    (allowed : (Access.read (s.reg 12 + off) .double).permitted s.mem = true) : DataGrants [digitRead off] s := by
  have permitted : (Access.read (s.reg 12#5 + off) .double).permitted s.mem = true := allowed
  simp [DataGrants, digitRead, load, Crypto.X25519.Add.RISCV64.scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, permitted]

private theorem one_round_grants (s : CPU) (off : Addr) (good : off.toNat % 8 = 0) (fits : off.toNat + 8 ≤ 32)
    (can : RoundGrants s) : DataGrants (round off) s ∧ RoundGrants (execute (round off) s) := by
  have digitAddress := can.right off.toNat good fits
  rw [BitVec.ofNat_toNat] at digitAddress
  let roundBody := product ++ extendProduct ++ factor ++ correction ++ extendCorrection ++ shiftLimb
  have shape : round off = [digitRead off] ++ roundBody := by
    simp only [round, digitRead, roundBody, List.append_assoc]
  have pointer : (execute [digitRead off] s).reg 13 = s.reg 13 := by
    apply same_register
    change ([digitRead 0].all fun op => !(op.target == some 13)) = true
    decide +kernel
  have afterDigit : SizedWindows 40 [13] [] (execute [digitRead off] s) := by
    constructor
    · intro r member n aligned fit
      have eq : r = 13 := by simpa using member
      subst r
      rw [pointer]
      exact permitted_after _ s _ (can.constants.read 13 (by simp) n aligned fit)
    · simp
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [shape, dataGrants_append]
    exact ⟨digit_grant s off digitAddress, phase_grants afterDigit (by decide +kernel)⟩
  · intro n alignment fit
    rw [round_permissions s off 12 (.inl rfl)]
    exact permitted_after _ s _ (can.right n alignment fit)
  · constructor
    · intro r member n aligned fit
      have eq : r = 13 := by simpa using member
      subst r
      rw [round_permissions s off 13 (.inr rfl)]
      exact permitted_after _ s _ (can.constants.read 13 (by simp) n aligned fit)
    · simp

private theorem rounds_grants (s : CPU) (plan : List Addr)
    (range : ∀ off ∈ plan, off.toNat % 8 = 0 ∧ off.toNat + 8 ≤ 32)
    (can : RoundGrants s) : DataGrants (roundSequence plan) s ∧ RoundGrants (execute (roundSequence plan) s) := by
  induction plan generalizing s with
  | nil => exact ⟨trivial, can⟩
  | cons off rest ih =>
    obtain ⟨good, bound⟩ := range off (List.mem_cons_self ..)
    obtain ⟨front, passed⟩ := one_round_grants s off good bound can
    obtain ⟨tail, final⟩ := ih (execute (round off) s) (fun slot member => range slot (List.mem_cons_of_mem _ member)) passed
    refine ⟨?_, ?_⟩
    · simp only [roundSequence, List.flatMap_cons, dataGrants_append]
      exact ⟨front, tail⟩
    · simpa only [roundSequence, List.flatMap_cons, execute, List.foldl_append] using final

private def reduceCode : List Op := subtract ++ select

private def computation : List Op := (roundSequence offsets ++ reduceCode) ++ writeResult
private def reload : List Op := restore.take 4
private def finish : List Op := restore.drop 4

set_option maxRecDepth 32768 in
private theorem program_sections : program = (entry ++ computation) ++ (reload ++ finish) := by decide +kernel

private theorem stack_ready (s : CPU) : (execute computation (execute entry s)).reg 2 = savedStack s :=
  (same_register computation (execute entry s) 2 (by decide +kernel)).trans (entry_effect s).stack

private theorem prepared_rounds (s : CPU) (can : CallGrants s) : RoundGrants (execute entry s) := by
  let ready := execute entry s
  have init : EntryResult s ready := entry_effect s
  refine ⟨?_, ⟨?_, by simp⟩⟩
  · intro off align fit
    change (Access.read (ready.reg 12 + BitVec.ofNat 64 off) .double).permitted ready.mem = true
    rw [init.right]
    exact permitted_after entry s _ (can.right off align fit)
  · intro r valid off align fit
    have same : r = 13 := by simpa using valid
    subst r
    change (Access.read (ready.reg 13 + BitVec.ofNat 64 off) .double).permitted ready.mem = true
    rw [init.table]
    exact permitted_after entry s _ (can.table off align fit)

set_option maxRecDepth 12000 in
private theorem compute_grants (s : CPU) (can : CallGrants s) : DataGrants computation (execute entry s) := by
  let ready := execute entry s
  let rev := execute (roundSequence offsets) ready
  let reduced := execute reduceCode rev
  have window : ∀ off ∈ offsets, off.toNat % 8 = 0 ∧ off.toNat + 8 ≤ 32 := by
    intro off member
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨multiply, exitRound⟩ := rounds_grants ready offsets window (prepared_rounds s can)
  have reduceGrants : DataGrants reduceCode rev := phase_grants exitRound.constants (by decide +kernel)
  have outReg : reduced.reg 10 = s.reg 10 := by
    have unchanged : (execute (roundSequence offsets ++ reduceCode) ready).reg 10 = ready.reg 10 :=
      same_register _ ready 10 (by decide +kernel)
    have out : (execute (roundSequence offsets ++ reduceCode) ready) = reduced := by
      simp only [execute, List.foldl_append, reduced, rev]
    rw [out] at unchanged
    exact unchanged.trans (entry_effect s).output
  have output : SizedWindows 32 [] [10] reduced := by
    constructor
    · simp
    · intro r valid off align fit
      have same : r = 10 := by simpa using valid
      subst r
      rw [outReg]
      exact permitted_after reduceCode rev _
        (permitted_after (roundSequence offsets) ready _ (permitted_after entry s _ (can.result off align fit)))
  have storeGrants : DataGrants writeResult reduced := phase_grants output (by decide +kernel)
  simp only [computation, dataGrants_append]
  exact ⟨⟨multiply, reduceGrants⟩, by simpa only [execute, List.foldl_append, reduced, rev] using storeGrants⟩

set_option maxRecDepth 12000 in
theorem call_grants (s : CPU) (can : CallGrants s) : DataGrants program s := by
  let ready := execute entry s
  let saved := execute computation ready
  have restore : SizedWindows 32 [2] [] saved := by
    constructor
    · intro r valid off align fit
      have same : r = 2 := by simpa using valid
      subst r
      have stack : saved.reg 2 = savedStack s := stack_ready s
      rw [stack]
      exact permitted_after computation ready _ (permitted_after entry s _ (can.stackRead off align fit))
    · simp
  have pop : DataGrants reload saved := phase_grants restore (by decide +kernel)
  have empty : SizedWindows 0 [] [] (execute reload saved) := ⟨by simp, by simp⟩
  have last := phase_grants empty (ops := finish) (by decide +kernel)
  rw [program_sections, dataGrants_append, dataGrants_append, dataGrants_append]
  exact ⟨⟨entry_grants s can, compute_grants s can⟩,
    by simpa only [execute, List.foldl_append, saved, ready] using And.intro pop last⟩

end Crypto.P256.ModMul.RISCV64
