import Proofs.Ed25519Verify.RISCV64KeyGate
import Reference.Ed25519ScalarAdd

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute scalar dataEvents)
open Crypto.X25519.Add (Words)

def orderSetup : List Op := [scalar (.auipc 28 4096#64) 4, scalar (.addi 28 28 0x6da#64) 4]
def orderSetupState (s : CPU) := execute orderSetup s

def wordLoad (i : Fin 4) : List Op :=
  [scalar (.load .double 5 18 (BitVec.ofNat 64 (32 + 8 * i.val))) 4,
    scalar (.load .double 6 28 (BitVec.ofNat 64 (8 * i.val))) 4]

def scalarWordSite (i : Fin 4) : Nat := 86 + 16 * (3 - i.val)
def scalarWordIndex (i : Fin 4) : Nat := 26 + 4 * (3 - i.val)

def lessEdge (i : Fin 4) : Op :=
  scalar (.branch .ltu 5 6 (BitVec.ofNat 64 (152 - (scalarWordSite i + 8)))) 4

def greaterEdge (i : Fin 4) : Op :=
  scalar (.branch .ltu 6 5 (BitVec.ofNat 64 (416 - (scalarWordSite i + 12)))) 4

def equalReject : Op := scalar (.jump 266#64) 2

set_option maxRecDepth 16000 in
theorem scalar_gate_decodes :
    (parcels 24 2).mapM decodeChunk = some orderSetup ∧
    (∀ i : Fin 4, (parcels (scalarWordIndex i) 4).mapM decodeChunk =
      some (wordLoad i ++ [lessEdge i, greaterEdge i])) ∧
    (parcels 42 1).mapM decodeChunk = some [equalReject] := by decide +kernel

theorem orderSetup_effect (s : CPU) :
    let out := orderSetupState s
    out.pc = s.pc + 8#64 ∧ out.reg 28 = s.pc + 0x16da#64 ∧
      out.reg 18 = s.reg 18 ∧ out.reg 2 = s.reg 2 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [orderSetupState, orderSetup, scalar, execute, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

def signatureWord (s : CPU) (i : Fin 4) := s.mem.read64 (s.reg 18 + BitVec.ofNat 64 (32 + 8 * i.val))
def orderWord (s : CPU) (i : Fin 4) := s.mem.read64 (s.reg 28 + BitVec.ofNat 64 (8 * i.val))

structure WordLoaded (i : Fin 4) (s out : CPU) : Prop where
  left : out.reg 5 = signatureWord s i
  right : out.reg 6 = orderWord s i
  ctrl : out.pc = s.pc + 8#64
  memory : out.mem = s.mem
  stack : out.reg 2 = s.reg 2
  signature : out.reg 18 = s.reg 18
  table : out.reg 28 = s.reg 28

theorem wordLoad_effect (i : Fin 4) (s : CPU) : WordLoaded i s (execute (wordLoad i) s) := by
  constructor <;>
    simp (config := {decide := true}) [wordLoad, dataEvents, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.advance, CPU.reg, CPU.put, signatureWord, orderWord, BitVec.add_assoc] <;> rfl

def wordCheck (i : Fin 4) (s : CPU) :=
  let t := execute (wordLoad i) s
  let u := (lessEdge i).step t
  if (signatureWord s i).toNat < (orderWord s i).toNat then u else (greaterEdge i).step u

structure WordChecked (i : Fin 4) (base : Addr) (s out : CPU) : Prop where
  pc : out.pc = base + (if (signatureWord s i).toNat < (orderWord s i).toNat then 152#64
    else if (orderWord s i).toNat < (signatureWord s i).toNat then 416#64
    else BitVec.ofNat 64 (scalarWordSite i + 16))
  memory : out.mem = s.mem
  stack : out.reg 2 = s.reg 2
  signature : out.reg 18 = s.reg 18
  table : out.reg 28 = s.reg 28

private theorem unsigned_branch (s : CPU) (d : Addr) (r t : Crypto.RISCV64.Reg) :
    let out := (scalar (.branch .ltu r t d) 4).step s
    out = if (s.reg r).toNat < (s.reg t).toNat then {s with pc := s.pc + d} else s.advance 4 := by
  simp [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Branch.taken, BitVec.ult_eq_decide]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem wordCheck_effect (i : Fin 4) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (scalarWordSite i)) :
    WordChecked i base s (wordCheck i s) := by
  let t := execute (wordLoad i) s
  have load := wordLoad_effect i s
  have branch1 : (lessEdge i).step t = if (signatureWord s i).toNat < (orderWord s i).toNat then
      {t with pc := t.pc + BitVec.ofNat 64 (152 - (scalarWordSite i + 8))} else t.advance 4 := by
    unfold lessEdge
    rw [unsigned_branch, show t.reg 5 = _ from load.left, show t.reg 6 = _ from load.right]
  have branch2 : (greaterEdge i).step (t.advance 4) = if (orderWord s i).toNat < (signatureWord s i).toNat then
      {t.advance 4 with pc := (t.advance 4).pc + BitVec.ofNat 64 (416 - (scalarWordSite i + 12))}
      else (t.advance 4).advance 4 := by
    unfold greaterEdge
    rw [unsigned_branch]
    change (if (t.reg 6).toNat < (t.reg 5).toNat then _ else _) = _
    rw [show t.reg 5 = _ from load.left, show t.reg 6 = _ from load.right]
  unfold wordCheck
  dsimp only
  rw [show execute (wordLoad i) s = t from rfl, branch1]
  split
  · rename_i yes
    refine ⟨?_, load.memory, load.stack, load.signature, load.table⟩
    change t.pc + _ = base + (if _ then 152#64 else _)
    rw [if_pos yes, load.ctrl, pc]
    fin_cases i <;> simp only [scalarWordSite] <;> bv_omega
  · rename_i no
    rw [branch2]
    split
    · rename_i yes
      refine ⟨?_, load.memory, load.stack, load.signature, load.table⟩
      change t.pc + 4#64 + _ = base + (if _ then 152#64 else if _ then 416#64 else _)
      rw [if_neg no, if_pos yes, load.ctrl, pc]
      fin_cases i <;> simp only [scalarWordSite] <;> bv_omega
    · rename_i only
      refine ⟨?_, load.memory, load.stack, load.signature, load.table⟩
      change t.pc + 4#64 + 4#64 = base + (if _ then 152#64 else if _ then 416#64 else _)
      rw [if_neg no, if_neg only, load.ctrl, pc, BitVec.ofNat_add]
      bv_omega

/-- The two native unsigned branches implement a three-way comparison for each limb. -/
def comparesLess (s : CPU) : List (Fin 4) → Bool
  | [] => false
  | i :: rest =>
    if (signatureWord s i).toNat < (orderWord s i).toNat then true
    else if (orderWord s i).toNat < (signatureWord s i).toNat then false
    else comparesLess s rest

def orderedValue (word : Fin 4 → Addr) : Nat :=
  (word 0).toNat + 2^64 * (word 1).toNat + 2^128 * (word 2).toNat + 2^192 * (word 3).toNat

theorem comparesLess_value (s : CPU) :
    comparesLess s [3, 2, 1, 0] = true ↔ orderedValue (signatureWord s) < orderedValue (orderWord s) := by
  have l0 := (signatureWord s 0).isLt
  have l1 := (signatureWord s 1).isLt
  have l2 := (signatureWord s 2).isLt
  have l3 := (signatureWord s 3).isLt
  have r0 := (orderWord s 0).isLt
  have r1 := (orderWord s 1).isLt
  have r2 := (orderWord s 2).isLt
  have r3 := (orderWord s 3).isLt
  simp only [comparesLess, orderedValue]
  repeat' split
  all_goals simp only [Bool.true_eq, Bool.false_eq_true, true_iff, false_iff]; omega

def scanWords : List (Fin 4) → CPU → CPU
  | [], s => equalReject.step s
  | i :: rest, s =>
    let t := wordCheck i s
    if signatureWord s i = orderWord s i then scanWords rest t else t

private theorem wordCheck_invariant {i : Fin 4} {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 (scalarWordSite i)) :
    ∀ j, signatureWord (wordCheck i s) j = signatureWord s j ∧
      orderWord (wordCheck i s) j = orderWord s j := by
  have result := wordCheck_effect i base s pc
  intro j
  exact ⟨by rw [signatureWord, result.memory, result.signature]; rfl,
    by rw [orderWord, result.memory, result.table]; rfl⟩

def scalarPositions (n : Nat) : List (Fin 4) :=
  match n with
  | 0 => []
  | 1 => [0]
  | 2 => [1, 0]
  | 3 => [2, 1, 0]
  | _ => [3, 2, 1, 0]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem scanWords_effect (n : Nat) (bounded : n ≤ 4) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (150 - 16 * n)) :
    let t := scanWords (scalarPositions n) s
    t.pc = base + (if comparesLess s (scalarPositions n) then 152#64 else 416#64) ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 28 = s.reg 28 := by
  induction n generalizing s with
  | zero =>
    change (equalReject.step s).pc = base + 416#64 ∧
      (equalReject.step s).mem = s.mem ∧ (equalReject.step s).reg 2 = s.reg 2 ∧
      (equalReject.step s).reg 18 = s.reg 18 ∧ (equalReject.step s).reg 28 = s.reg 28
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    change s.pc + 266#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have positions : scalarPositions (n + 1) = i :: scalarPositions n := by
      have hi : n ≤ 3 := by omega
      interval_cases n <;> rfl
    rw [positions]
    have location : scalarWordSite i = 150 - 16 * (n + 1) := by
      change 86 + 16 * (3 - n) = _
      omega
    have successor : scalarWordSite i + 16 = 150 - 16 * n := by
      rw [location]
      omega
    have prior : s.pc = base + BitVec.ofNat 64 (scalarWordSite i) := by rw [location]; exact pc
    let t := wordCheck i s
    have step := wordCheck_effect i base s prior
    by_cases eq : signatureWord s i = orderWord s i
    · have next : t.pc = base + BitVec.ofNat 64 (150 - 16 * n) := by
        rw [step.pc, eq, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _), successor]
      have result := ih (by omega) t next
      have matchWords (xs : List (Fin 4)) : comparesLess t xs = comparesLess s xs := by
        induction xs with
        | nil => rfl
        | cons j js tail =>
          have l : signatureWord t j = signatureWord s j := (wordCheck_invariant prior j).1
          have r : orderWord t j = orderWord s j := (wordCheck_invariant prior j).2
          simp only [comparesLess, l, r, tail]
      simpa only [scanWords, if_pos eq, comparesLess, eq, Nat.lt_irrefl, if_false] using
        And.intro (by simpa only [matchWords] using result.1)
          ⟨result.2.1.trans step.memory, result.2.2.1.trans step.stack,
            result.2.2.2.1.trans step.signature, result.2.2.2.2.trans step.table⟩
    · rw [show scanWords (i :: scalarPositions n) s = t from if_neg eq]
      have unequal : (signatureWord s i).toNat ≠ (orderWord s i).toNat :=
        fun same => eq (BitVec.eq_of_toNat_eq same)
      refine ⟨?_, step.memory, step.stack, step.signature, step.table⟩
      rw [step.pc]
      by_cases smaller : (signatureWord s i).toNat < (orderWord s i).toNat
      · simp only [comparesLess, if_pos smaller, if_true]
      · have larger : (orderWord s i).toNat < (signatureWord s i).toNat := by omega
        simp only [comparesLess, if_neg smaller, if_pos larger, Bool.false_eq_true, if_false]

def scalarGate (s : CPU) := scanWords (scalarPositions 4) (orderSetupState s)

theorem scalarGate_effect (base : Addr) (s : CPU) (pc : s.pc = base + 78#64) :
    let t := scalarGate s
    t.pc = base + (if orderedValue (signatureWord (orderSetupState s)) <
      orderedValue (orderWord (orderSetupState s)) then 152#64 else 416#64) ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 := by
  have setup := orderSetup_effect s
  have next : (orderSetupState s).pc = base + BitVec.ofNat 64 (150 - 16 * 4) := by
    rw [setup.1, pc, BitVec.add_assoc]
    rfl
  obtain ⟨returned, mem, sp, sig, _⟩ := scanWords_effect 4 (by decide) base (orderSetupState s) next
  refine ⟨?_, mem.trans setup.2.2.2.2, sp.trans setup.2.2.2.1, sig.trans setup.2.2.1⟩
  simpa only [scalarPositions, comparesLess_value] using returned

end Crypto.Ed25519.Verify.RISCV64
