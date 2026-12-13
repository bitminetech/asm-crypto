import Proofs.ChaCha20.RISCV64BlockPath
import Proofs.ChaCha20.XorMemory
import Proofs.HMACSHA256.RISCV64Program
import Proofs.RISCV64.RegionPermissions

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Width Access InRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)

def Op.accesses (op : Op) (s : CPU) : List Access :=
  match op with
  | .core instruction => instruction.accesses s
  | .addImmediateWord .. => [.fetch s.pc op.width]

def dataObservations : List Op → CPU → List Access
  | [], _ => []
  | i :: tail, s => (i.accesses s).drop 1 ++ dataObservations tail (i.step s)

theorem data_observations_append (a b : List Op) (s : CPU) :
    dataObservations (a ++ b) s = dataObservations a s ++ dataObservations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i more ih =>
    change (i.accesses s).drop 1 ++ dataObservations (more ++ b) (i.step s) = _
    rw [ih]
    exact (List.append_assoc _ _ _).symm

private def wordIn (off : Addr) (extent : Nat) : Bool :=
  decide (off.toNat + 4 ≤ extent ∧ off.toNat % 4 = 0)

private def doubleIn (off : Addr) (extent : Nat) : Bool :=
  decide (off.toNat + 8 ≤ extent ∧ off.toNat % 8 = 0)

private def blockMemoryFits (op : Op) : Bool :=
  match op with
  | .core (.scalar ⟨.load .word _ r off, _⟩) =>
    if r = keyReg then wordIn off 32 else if r = counterReg then wordIn off 4 else r == nonceReg && wordIn off 12
  | .core (.scalar ⟨.store .word _ r off, _⟩) => r == outputReg && wordIn off 64
  | .core (.scalar ⟨.load .double _ r off, _⟩) |
    .core (.scalar ⟨.store .double _ r off, _⟩) => r == 2#5 && doubleIn off 96
  | .core (.scalar ⟨.load .., _⟩) | .core (.scalar ⟨.store .., _⟩) => false
  | _ => true

private def blockSiteFits (site : Nat × Op) : Bool :=
  decide (site.1 % 2 = 0 ∧ site.1 + site.2.width ≤ blockSize) && blockMemoryFits site.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
private theorem all_block_sites_fit : (blockCode.map (List.all · blockSiteFits)).getD false = true := by
  decide +kernel

structure BlockGrants (base : Addr) (s : CPU) : Prop where
  baseAligned : base.toNat % 2 = 0
  executable : s.mem.canExec base blockSize = true
  keyAligned : (key s).toNat % 4 = 0
  counterAligned : (s.reg counterReg).toNat % 4 = 0
  nonceAligned : (nonce s).toNat % 4 = 0
  targetAligned : (destination s).toNat % 4 = 0
  stackAligned : (s.reg 2#5).toNat % 8 = 0
  keyReadable : s.mem.canRead (key s) 32 = true
  counterReadable : s.mem.canRead (s.reg counterReg) 4 = true
  nonceReadable : s.mem.canRead (nonce s) 12 = true
  targetWritable : s.mem.canWrite (destination s) 64 = true
  stackReadable : s.mem.canRead (s.reg 2#5) 96 = true
  stackWritable : s.mem.canWrite (s.reg 2#5) 96 = true

private theorem inWord (p : Addr) (off : Addr) (n : Nat) (fit : wordIn off n = true) :
    InRegion p n (p + off) .word := by
  obtain ⟨limit, align⟩ := of_decide_eq_true fit
  exact ⟨off.toNat, limit, align, by simp⟩

private theorem inDouble (p : Addr) (off : Addr) (n : Nat) (fit : doubleIn off n = true) :
    InRegion p n (p + off) .double := by
  obtain ⟨limit, align⟩ := of_decide_eq_true fit
  exact ⟨off.toNat, limit, align, by simp⟩

theorem block_fetch_granted {base : Addr} {s : CPU}
    (aligned : base.toNat % 2 = 0) (executable : s.mem.canExec base blockSize = true)
    (off width : Nat) (pc : s.pc = atByte base off) (even : off % 2 = 0) (fits : off + width ≤ blockSize) :
    (Access.fetch s.pc width).permitted s.mem = true := by
  simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · rw [pc, atByte, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [pc, ← show atByte (atByte base off) i = atByte base off + BitVec.ofNat 64 i from rfl, atByte_add]
    exact (allPerm_true_iff _ _ _ _).mp executable _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3900000 in
private theorem block_data_granted {base : Addr} {s : CPU} (grants : BlockGrants base s)
    (op : Op) (known : blockMemoryFits op = true) :
    ∀ a ∈ (op.accesses s).drop 1, a.permitted s.mem = true := by
  intro a inside
  cases op with
  | addImmediateWord _ _ _ _ =>
    simp [Op.accesses] at inside
  | core op =>
    cases op <;> simp only [Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, List.drop_succ_cons, List.drop_zero] at inside
    all_goals try contradiction
    rename_i instruction
    rcases instruction with ⟨op, width⟩
    cases op <;> simp only [Crypto.RISCV64.Op.accesses, List.mem_singleton, List.not_mem_nil] at inside
    all_goals try contradiction
    all_goals subst a
    case load w dst b off =>
      cases w <;> simp only [blockMemoryFits, reduceCtorEq] at known
      · by_cases key : b = keyReg
        · subst b
          simp only [if_pos rfl] at known
          exact (inWord _ _ _ known).permitted_read grants.keyAligned grants.keyReadable
        · rw [if_neg key] at known
          by_cases counter : b = counterReg
          · subst b
            simp only [if_pos rfl] at known
            exact (inWord _ _ _ known).permitted_read grants.counterAligned grants.counterReadable
          · rw [if_neg counter, Bool.and_eq_true, beq_iff_eq] at known
            obtain ⟨rfl, fit⟩ := known
            exact (inWord _ _ _ fit).permitted_read grants.nonceAligned grants.nonceReadable
      · obtain ⟨rfl, fit⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using known
        exact (inDouble _ _ _ fit).permitted_read grants.stackAligned grants.stackReadable
    case store w src b off =>
      cases w <;> simp only [blockMemoryFits, reduceCtorEq] at known
      · obtain ⟨rfl, fit⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using known
        exact (inWord _ _ _ fit).permitted_write grants.targetAligned grants.targetWritable
      · obtain ⟨rfl, fit⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using known
        exact (inDouble _ _ _ fit).permitted_write grants.stackAligned grants.stackWritable

theorem block_decoded_site {off : Nat} {op : Op} (decoded : decodeAt off = some op) :
    (off % 2 = 0 ∧ off + op.width ≤ blockSize) ∧ blockMemoryFits op = true := by
  unfold decodeAt Crypto.Keccak256.instructionAt at decoded
  obtain ⟨sites, code, picked⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨site, found, resolved⟩ := Option.bind_eq_some_iff.mp picked
  have actual : site = (off, op) := Prod.ext (by simpa using List.find?_some found) (Option.some.inj resolved)
  have checks := all_block_sites_fit
  rw [code] at checks
  have ok := List.all_eq_true.mp checks site (List.mem_of_find?_eq_some found)
  simpa only [actual, blockSiteFits, Bool.and_eq_true, decide_eq_true_eq] using ok

theorem block_fetch_site {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (aligned : base.toNat % 2 = 0) (executable : s.mem.canExec base blockSize = true)
    (pc : s.pc = atByte base off) (decoded : decodeAt off = some op) :
    (Access.fetch s.pc op.width).permitted s.mem = true := by
  have fit := (block_decoded_site decoded).1
  exact block_fetch_granted aligned executable off op.width pc fit.1 fit.2

set_option maxHeartbeats 3300000 in
theorem block_step_granted {base : Addr} {s : CPU} {off : Nat} {op : Op}
    (grants : BlockGrants base s) (pc : s.pc = atByte base off) (decoded : decodeAt off = some op) :
    (op.accesses s).all (Access.permitted s.mem) = true := by
  have ok := block_decoded_site decoded
  have fetch := block_fetch_granted grants.baseAligned grants.executable off op.width pc ok.1.1 ok.1.2
  have data := block_data_granted grants op ok.2
  have all (rest : List Access) (h : op.accesses s = .fetch s.pc op.width :: rest) :
      (op.accesses s).all (Access.permitted s.mem) = true := by
    rw [h] at data ⊢
    simp only [List.drop_succ_cons, List.drop_zero] at data
    exact Bool.and_eq_true_iff.mpr ⟨fetch, List.all_eq_true.mpr data⟩
  cases op <;> exact all _ rfl

end Crypto.ChaCha20.RISCV64
