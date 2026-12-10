import Proofs.BlsG1Add.RISCVStandardSelectPath
import Proofs.BlsG1Double.SelectMemory

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations)

inductive Candidate where
  | first | second | general | doubled | infinity

def Candidate.address : Candidate → CPU → Addr
  | .first, s => s.reg 10#5
  | .second, s => s.reg 11#5
  | .general, s => s.reg 29#5+576#64
  | .doubled, s => s.reg 29#5+288#64
  | .infinity, s => s.reg 29#5

def choice (fi si u v : Bool) : Candidate :=
  select fi si u v .first .second .general .doubled .infinity

def Masks (s : CPU) (fi si u v : Bool) : Prop :=
  s.reg 17#5 = mask fi ∧ s.reg 16#5 = mask si ∧ s.reg 15#5 = mask u ∧ s.reg 14#5 = mask v

theorem selected_candidate (s : CPU) {fi si u v : Bool} (known : Masks s fi si u v) :
    selectedWord s = s.mem.read64 ((choice fi si u v).address s) := by
  rw [select_with_masks _ _ _ _ _ known.1 known.2.1 known.2.2.1 known.2.2.2]
  exact (map_select (fun c : Candidate => s.mem.read64 (c.address s)) fi si u v
    .first .second .general .doubled .infinity).symm

structure SelectionRights (s : CPU) : Prop where
  sourceValid : ∀ c : Candidate, (copiedRegion (c.address s) 18).Valid
  outputValid : (copiedRegion (s.reg 12#5) 18).Valid
  aliases : ∀ c : Candidate, s.reg 12#5 = c.address s ∨
    (copiedRegion (s.reg 12#5) 18).Disjoint (copiedRegion (c.address s) 18)
  inputRead : ∀ (c : Candidate) (i : Fin 18),
    (Access.read (c.address s + BitVec.ofNat 64 (8 * (Fin.val i))) .double).permitted s.mem = true
  outputWrite : ∀ i : Fin 18,
    (Access.write (s.reg 12#5+BitVec.ofNat 64 (8 * (Fin.val i))) .double).permitted s.mem = true

def selectionMemory (s : CPU) (kind : Candidate) (n : Nat) : Memory :=
  writeWords s.mem (s.reg 12#5) (fun i => s.mem.read64 (kind.address s + BitVec.ofNat 64 (8 * i))) n

def selectLoop (s : CPU) : Nat → CPU
  | 0 => s
  | k+1 => execute iterationCode (selectLoop s k)

structure LoopFacts (s t : CPU) (n : Nat) (fi si u v : Bool) : Prop where
  memory : t.mem = selectionMemory s (choice fi si u v) n
  candidates : ∀ c : Candidate, c.address t = c.address s + BitVec.ofNat 64 (8 * n)
  target : t.reg 12#5 = s.reg 12#5 + BitVec.ofNat 64 (8 * n)
  pc : t.pc = if n = 18 then s.pc+86#64 else s.pc
  counter : t.reg 7#5 = BitVec.ofNat 64 (18 - n)
  masks : Masks t fi si u v

private theorem same_write {m : Memory} {s : CPU} {p : Addr} (r : (Access.write p .double).permitted s.mem = true)
    (permission : m.canWrite p 8 = s.mem.canWrite p 8) : (Access.write p .double).permitted m = true := by
  change ((p.toNat % 8 == 0) && m.canWrite p 8) = true
  rw [permission]
  exact r

theorem loop_rights {s t : CPU} {n : Nat} {fi si u v : Bool}
    (rights : SelectionRights s) (past : LoopFacts s t n fi si u v) (fits : n < 18) : WordGrants t := by
  have rd (c : Candidate) : (Access.read (c.address t) .double).permitted t.mem = true := by
    rw [past.candidates]
    let address := c.address s + BitVec.ofNat 64 (8 * n)
    have permission := rights.inputRead c ⟨n,fits⟩
    change ((address.toNat % 8 == 0) && s.mem.canRead address 8) = true at permission
    change ((address.toNat % 8 == 0) && t.mem.canRead address 8) = true
    rw [Bool.and_eq_true] at permission ⊢
    refine ⟨permission.1,?_⟩
    rw [past.memory,selectionMemory]
    exact writeWords_canRead _ _ _ _ _ _ permission.2
  have wr : (Access.write (t.reg 12#5) .double).permitted t.mem = true := by
    rw [past.target]
    refine same_write (rights.outputWrite ⟨n,fits⟩) ?_
    rw [past.memory, selectionMemory, writeWords_canWrite]
  exact ⟨rd .general, rd .doubled, rd .infinity, rd .first, rd .second, wr⟩

theorem selection_loop (s : CPU) {fi si u v : Bool} (rights : SelectionRights s)
    (counter : s.reg 7#5 = 18#64) (masks : Masks s fi si u v)
    (n : Nat) (bound : n ≤ 18) : LoopFacts s (selectLoop s n) n fi si u v := by
  have commute (a b c : Addr) : (a+b)+c = (a+c)+b := by
    rw [BitVec.add_assoc,BitVec.add_comm b c,← BitVec.add_assoc]
  induction n with
  | zero =>
    refine ⟨rfl, ?_, ?_, rfl, counter, masks⟩ <;> simp [selectLoop]
  | succ k ih =>
    let t := selectLoop s k
    let next := execute iterationCode t
    have past : LoopFacts s t k fi si u v := ih (by omega)
    have step : SelectIteration t next := iteration_effect t
    have old (i : Nat) (after : k ≤ i) (fits : i < 18) :
        t.mem.read64 ((choice fi si u v).address s + BitVec.ofNat 64 (8 * i)) =
        s.mem.read64 ((choice fi si u v).address s + BitVec.ofNat 64 (8 * i)) := by
      rw [past.memory,selectionMemory]
      exact later_read _ _ _ _ _ _ _ rights.outputValid (rights.sourceValid _) (rights.aliases _) after fits
    change LoopFacts s next (k+1) fi si u v
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [step.mem, selected_candidate t past.masks, past.candidates, past.target, old _ (by omega) (by omega), past.memory]
      rfl
    · intro candidate
      cases candidate <;> simp only [Candidate.address]
      · rw [step.first]
        have same := past.candidates .first
        change t.reg 10#5 = _ at same
        rw [same,BitVec.add_assoc,← BitVec.ofNat_add]
        congr 2
      · rw [step.second]
        have same := past.candidates .second
        change t.reg 11#5 = _ at same
        rw [same,BitVec.add_assoc,← BitVec.ofNat_add]
        congr 2
      · rw [step.work, commute _ (8#64) (576#64)]
        have same := past.candidates .general
        change t.reg 29#5+576#64 = _ at same
        rw [same,BitVec.add_assoc,← BitVec.ofNat_add]
        congr 2
      · rw [step.work, commute _ (8#64) (288#64)]
        have same := past.candidates .doubled
        change t.reg 29#5+288#64 = _ at same
        rw [same,BitVec.add_assoc,← BitVec.ofNat_add]
        congr 2
      · rw [step.work]
        have same := past.candidates .infinity
        change t.reg 29#5 = _ at same
        rw [same,BitVec.add_assoc,← BitVec.ofNat_add]
        congr 2
    · rw [step.dst,past.target,BitVec.add_assoc,← BitVec.ofNat_add]
      congr 2
    · have early : k ≠ 18 := by omega
      have final : BitVec.ofNat 64 (18 - k) = 1#64 ↔ k+1 = 18 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change 18 - k = 1 ↔ k+1 = 18
        omega
      rw [step.pc, past.pc, if_neg early, past.counter]
      simp only [final]
    · rw [step.count,past.counter]
      apply BitVec.eq_of_toNat_eq
      have lo : 18 - k < 2^64 := by omega
      have hi : 18 - (k+1) < 2^64 := by omega
      simp only [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
      change (2^64-1+(18 - k)) % 2^64 = 18 - (k+1)
      rw [show 2^64-1+(18 - k) = 18 - (k+1)+2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · exact ⟨(step.masks 3).trans past.masks.1,(step.masks 2).trans past.masks.2.1,
        (step.masks 1).trans past.masks.2.2.1,(step.masks 0).trans past.masks.2.2.2⟩

def loopTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopTrace s n ++ observations (aesOps iterationCode) (selectLoop s n)

theorem loop_path {initial s : CPU} (placed : Placed initial s) (pc : s.pc = Image.selector.addr initial+208#64)
    {fi si u v : Bool} (rights : SelectionRights s) (counter : s.reg 7#5 = 18#64) (masks : Masks s fi si u v)
    (n : Nat) (bound : n ≤ 18) : Path initial s (loopTrace s n) (selectLoop s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    have head := ih (by omega)
    have known := selection_loop s rights counter masks k (by omega)
    have atLoop : (selectLoop s k).pc = Image.selector.addr initial+208#64 := by
      rw [known.pc, if_neg (by omega : k ≠ 18), pc]
    exact head.append (selected_iteration (head.keeps_placed placed) atLoop (loop_rights rights known (by omega)))

end Crypto.BlsG1Add.Standard.RISCV64
