import Proofs.AES128CTR.ARM64CTRMemory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta XorWrites)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference (AES128Schedule)

theorem target_suffix_outside (dst p : BitVec 64) (n k : Nat) (fits : n + k < 2 ^ 64)
    (outside : n + k ≤ (p - dst).toNat) : k ≤ (p - atByte dst n).toNat := by
  by_contra! within
  let j := (p - atByte dst n).toNat
  have addr : atByte (atByte dst n) j = p := address_reconstruct _ _
  rw [atByte_add] at addr
  rw [← addr, atByte_delta _ _ (by omega : n + j < 2 ^ 64)] at outside
  omega

attribute [local irreducible] runCtrIteration

theorem ctr_iteration_frame (s : Arm64.State) (access : CtrIterationAccess s) (p : BitVec 64)
    (outside : OutsideCtrBatch s p) (target : min 64 (remaining s) ≤ (p - s.readReg64 .x21).toNat) :
    (runCtrIteration s).mem.cells p = s.mem.cells p := by
  have stores : XorWrites (s.readReg64 .x20) s.sp (s.readReg64 .x21) (min 64 (remaining s))
      (ctrCipherBatch s).mem (runCtrIteration s).mem := (ctr_iteration_raw_effect s access).1
  exact (stores.2 p target).trans (ctr_cipher_batch_cells s access p outside)

def CtrMemoryFrame (s : Arm64.State) (n : Nat) (memory : Arm64.Memory) : Prop :=
  ∀ p, OutsideCtrBatch s p → completed s n ≤ (p - s.readReg64 .x21).toNat → memory.cells p = s.mem.cells p

private theorem extend_frame (s prior : Arm64.State) (memory : Arm64.Memory) (n : Nat)
    (previous : CtrMemoryFrame s n prior.mem)
    (frame : ∀ p, OutsideCtrBatch prior p → min 64 (remaining prior) ≤ (p - prior.readReg64 .x21).toNat →
      memory.cells p = prior.mem.cells p)
    (left : remaining prior = remaining s - 64 * n)
    (dest : prior.readReg64 .x21 = atByte (s.readReg64 .x21) (completed s n)) (stack : prior.sp = s.sp) :
    CtrMemoryFrame s (n + 1) memory := by
  let width := min 64 (remaining prior)
  have extent : completed s (n + 1) = completed s n + width := by
    change min (remaining s) (64 * (n + 1)) = min (remaining s) (64 * n) + min 64 (remaining prior)
    rw [completed_succ, left]
  have bound : completed s (n + 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.min_le_left ..) (s.readReg64 .x22).isLt
  intro p outside target
  have suffix : width ≤ (p - prior.readReg64 .x21).toNat := by
    rw [dest]
    exact target_suffix_outside _ _ _ _ (extent ▸ bound) (extent ▸ target)
  exact (frame p (outside.of_stack stack) suffix).trans (previous p outside (by omega))

attribute [local irreducible] runCtrBatches

theorem ctr_batches_frame (s : Arm64.State) (n : Nat)
    (access : ∀ i < n, CtrIterationAccess (runCtrBatches s i)) : CtrMemoryFrame s n (runCtrBatches s n).mem := by
  induction n with
  | zero => rw [runCtrBatches]; exact fun _ _ _ => rfl
  | succ n ih =>
    let prior := runCtrBatches s n
    have early : ∀ i < n, CtrIterationAccess (runCtrBatches s i) := fun i hi => access i (by omega)
    obtain ⟨left, _, dest, _, _, _, stack, _, _⟩ := ctr_batches_effect s n early
    rw [runCtrBatches]
    exact extend_frame s prior (runCtrIteration prior).mem n (ih early)
      (ctr_iteration_frame prior (access n (by omega))) left dest stack

def ctrKeySlot (s : Arm64.State) (i : Fin 11) : BitVec 64 := s.readReg64 .x19 + BitVec.ofNat 64 (64 * i.val)

structure CtrKeySeparation (s : Arm64.State) : Prop where
  stack : ∀ (r : Fin 11) (lane byte : Fin 8), OutsideCtrBatch s (atByte (planeAddress (ctrKeySlot s r) lane) byte.val)
  target : ∀ (r : Fin 11) (lane byte : Fin 8), remaining s ≤
    (atByte (planeAddress (ctrKeySlot s r) lane) byte.val - s.readReg64 .x21).toNat

private theorem batch_entry_schedule (s : Arm64.State) (access : CtrIterationAccess s) (r : Fin 11)
    (apart : ∀ lane byte : Fin 8, 64 ≤ (atByte (planeAddress (ctrKeySlot s r) lane) byte.val - s.sp).toNat) :
    encrypt4Schedule (batchEncryptEntry (ctrBatchStart s)) r = planeFrom s (ctrKeySlot s r) := by
  let start := ctrBatchStart s
  let call := batchEncryptEntry start
  have entry := ctr_batch_start_effect s access.active
  have mem : start.mem = s.mem := entry.2.1
  have sp : start.sp = s.sp := entry.2.2.1
  have key : start.readReg64 .x19 = s.readReg64 .x19 := entry.2.2.2.2.2.2.2.2.1
  have grants (i : Fin 8) : start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [mem, sp]
    exact access.stageWrite i
  have arg : call.readReg64 .x0 = s.readReg64 .x19 :=
    (batch_encrypt_entry_effect start entry.1 grants).2.1.trans key
  funext i
  change call.mem.read64 (planeAddress (call.readReg64 .x0 + BitVec.ofNat 64 (64 * r.val)) i) = _
  rw [arg]
  apply read64_eq_of_cells
  intro j
  let p := atByte (planeAddress (ctrKeySlot s r) i) j.val
  have outside : 64 ≤ (p - start.sp).toNat := by rw [sp]; exact apart i j
  exact (batch_call_preserves_cell start entry.1 grants p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) mem)

theorem ctr_batched_keys (s : Arm64.State) (schedule : AES128Schedule) (n : Nat)
    (access : ∀ i < n, CtrIterationAccess (runCtrBatches s i))
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (planeFrom s (ctrKeySlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega))
    (separate : CtrKeySeparation s) : CtrBatchesAccess s schedule n := by
  refine ⟨access, ?_⟩
  intro j within r b
  let prior := runCtrBatches s j
  have early : ∀ i < j, CtrIterationAccess (runCtrBatches s i) := fun i hi => access i (by omega)
  obtain ⟨_, _, _, base, _, _, sp, _, _⟩ := ctr_batches_effect s j early
  have slot : ctrKeySlot prior r = ctrKeySlot s r := by unfold ctrKeySlot; rw [base]
  have saved : planeFrom prior (ctrKeySlot prior r) = planeFrom s (ctrKeySlot s r) := by
    rw [slot]
    funext lane
    apply read64_eq_of_cells
    intro byte
    apply ctr_batches_frame s j early
    · exact separate.stack r lane byte
    · exact (Nat.min_le_left ..).trans (separate.target r lane byte)
  have entry := batch_entry_schedule prior (access j within) r (fun lane byte => by
    rw [slot, sp]
    exact (separate.stack r lane byte).batch)
  exact (congrArg (fun words => blockInPlanes words b) (entry.trans saved)).trans (keys r b)

end Crypto.AES128CTR.ARM64
