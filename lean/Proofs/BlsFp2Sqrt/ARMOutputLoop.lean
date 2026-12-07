import Proofs.BlsFp2Sqrt.ARMOutputStep
import Proofs.HMACSHA256.RegionSlice
import Proofs.BlsG1Add.ARMInfinityMemory

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Add.ARM64 (word_store_same)

def outLoop (s : State) : Nat → State
  | 0 => s
  | n+1 => runDecoded selectResult (outLoop s n)

def sourceArea (s : State) : Region := ⟨s.readReg64 .x13, 96⟩
def destinationArea (s : State) : Region := ⟨s.readReg64 .x14, 96⟩

def sourceWordAddress (s : State) (imaginary : Bool) (i : Nat) : Address :=
  (sourceArea s).base + BitVec.ofNat 64 (8*i + if s.pstate.z == imaginary then 0 else 48)

def outputWordAddress (s : State) (imaginary : Bool) (i : Nat) : Address :=
  (destinationArea s).base + BitVec.ofNat 64 (8*i + if imaginary then 48 else 0)

def wordArea (p : Address) : Region := ⟨p, 8⟩

structure OutputRights (s : State) : Prop where
  source : (sourceArea s).Valid
  target : (destinationArea s).Valid
  separate : (destinationArea s).Disjoint (sourceArea s)
  read : ∀ (which : Bool) (i : Fin 6), s.mem.canRead (sourceWordAddress s which i.val) 8 = true
  write : ∀ (which : Bool) (i : Fin 6), s.mem.canWrite (outputWordAddress s which i.val) 8 = true

theorem source_valid {s : State} (rights : OutputRights s) (b : Bool) (i : Fin 6) :
    (wordArea (sourceWordAddress s b i.val)).Valid := by
  exact regionSlice_valid _ _ _ rights.source (by change 8*i.val + _ + 8 ≤ 96; split <;> have := i.isLt <;> omega)

theorem dest_valid {s : State} (rights : OutputRights s) (b : Bool) (i : Fin 6) :
    (wordArea (outputWordAddress s b i.val)).Valid := by
  exact regionSlice_valid _ _ _ rights.target (by change 8*i.val + _ + 8 ≤ 96; cases b <;> simp <;> omega)

theorem source_member {s : State} (rights : OutputRights s) (b : Bool) (i : Fin 6)
    (p : Address) (inWord : (wordArea (sourceWordAddress s b i.val)).Contains p) :
    (sourceArea s).Contains p :=
  regionSlice_inside _ _ _ rights.source (by change 8*i.val + _ + 8 ≤ 96; split <;> have := i.isLt <;> omega) p inWord

theorem dest_member {s : State} (rights : OutputRights s) (b : Bool) (i : Fin 6)
    (p : Address) (inWord : (wordArea (outputWordAddress s b i.val)).Contains p) :
    (destinationArea s).Contains p :=
  regionSlice_inside _ _ _ rights.target (by change 8*i.val + _ + 8 ≤ 96; cases b <;> simp <;> omega) p inWord

def written (s : State) : Nat → Arm64.Memory
  | 0 => s.mem
  | n+1 =>
    ((written s n).write64 (outputWordAddress s false n) (s.mem.read64 (sourceWordAddress s false n))).write64
      (outputWordAddress s true n) (s.mem.read64 (sourceWordAddress s true n))

theorem written_frame {s : State} (rights : OutputRights s) (n : Nat) (bound : n ≤ 6)
    (p : Address) (outside : ¬(destinationArea s).Contains p) :
    (written s n).cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 6 := ⟨n, by omega⟩
    have off (b : Bool) : 8 ≤ (p - outputWordAddress s b n).toNat :=
      caller_outside_delta _ (dest_valid rights b i) p (fun hit => outside (dest_member rights b i p hit))
    rw [written, write64_cells_outside _ _ _ _ (off true), write64_cells_outside _ _ _ _ (off false)]
    exact ih (by omega)

theorem written_source {s : State} (rights : OutputRights s) (n : Nat) (bound : n ≤ 6)
    (b : Bool) (i : Fin 6) :
    (written s n).read64 (sourceWordAddress s b i.val) = s.mem.read64 (sourceWordAddress s b i.val) := by
  apply read64_eq_of_cells
  intro j
  apply written_frame rights n bound
  intro inside
  exact rights.separate _ ⟨inside, source_member rights b i _
    (caller_region_contains_offset _ (source_valid rights b i) j.val j.isLt)⟩

theorem written_canRead (s : State) (n : Nat) (p : Address)
    (read : s.mem.canRead p 8 = true) : (written s n).canRead p 8 = true := by
  induction n with
  | zero => exact read
  | succ n ih =>
    rw [written]
    exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ ih)

theorem written_canWrite (s : State) (n : Nat) (p : Address) :
    (written s n).canWrite p 8 = s.mem.canWrite p 8 := by
  induction n <;> simp_all [written]

structure OutputRun (s t : State) (n : Nat) : Prop where
  memory : t.mem = written s n
  source : t.readReg64 .x13 = (sourceArea s).base + BitVec.ofNat 64 (8*n)
  destination : t.readReg64 .x14 = (destinationArea s).base + BitVec.ofNat 64 (8*n)
  counter : t.readReg64 .x16 = BitVec.ofNat 64 (6-n)
  pc : t.pc = if n = 6 then s.pc + 40#64 else s.pc
  sp : t.sp = s.sp
  live : t.status = s.status
  flags : t.pstate = s.pstate

private theorem address_of (s t : State) (n : Nat) (held : OutputRun s t n) (b : Bool) :
    (if t.pstate.z == b then t.readReg64 .x13 else t.readReg64 .x13 + 48#64) =
      sourceWordAddress s b n := by
  rw [held.flags, held.source, sourceWordAddress]
  split <;> simp [*, BitVec.ofNat_add, BitVec.add_assoc]

private theorem target_of (s t : State) (n : Nat) (held : OutputRun s t n) (b : Bool) :
    (if b then t.readReg64 .x14 + 48#64 else t.readReg64 .x14) = outputWordAddress s b n := by
  rw [held.destination, outputWordAddress]
  cases b <;> simp [BitVec.ofNat_add, BitVec.add_assoc]

theorem output_rights {s t : State} {n : Nat} (rights : OutputRights s)
    (held : OutputRun s t n) (bound : n < 6) : CoefficientPermits t := by
  have allowed (b : Bool) : t.mem.canRead
      (if t.pstate.z == b then t.readReg64 .x13 else t.readReg64 .x13 + 48#64) 8 = true := by
    rw [address_of s t n held b, held.memory]
    exact written_canRead s n _ (rights.read b ⟨n, bound⟩)
  have output (b : Bool) : t.mem.canWrite
      (if b then t.readReg64 .x14 + 48#64 else t.readReg64 .x14) 8 = true := by
    rw [target_of s t n held b, held.memory, written_canWrite]
    exact rights.write b ⟨n, bound⟩
  cases flag : t.pstate.z
  · exact ⟨by simpa [flag] using allowed false, by simpa [flag] using allowed true, output false, output true⟩
  · exact ⟨by simpa [flag] using allowed true, by simpa [flag] using allowed false, output false, output true⟩

theorem output_loop (s : State) (rights : OutputRights s) (counter : s.readReg64 .x16 = 6#64)
    (n : Nat) (bound : n ≤ 6) : OutputRun s (outLoop s n) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [outLoop, sourceArea], by simp [outLoop, destinationArea],
      counter, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let t := outLoop s n
    have prev := ih (by omega)
    have step := output_step t (output_rights rights prev (by omega))
    have limb (b : Bool) : outputLimb t b = s.mem.read64 (sourceWordAddress s b n) := by
      have atAddress : outputLimb t b = t.mem.read64
          (if t.pstate.z == b then t.readReg64 .x13 else t.readReg64 .x13 + 48#64) := by
        unfold outputLimb
        split <;> rfl
      rw [atAddress, address_of s t n prev b, prev.memory]
      exact written_source rights n (by omega) b ⟨n, by omega⟩
    change OutputRun s (runDecoded selectResult t) (n+1)
    rw [step]
    refine ⟨?_, ?_, ?_, ?_, ?_, prev.sp, prev.live, prev.flags⟩
    · change outputMemory t = _
      have real := target_of s t n prev false
      have imag := target_of s t n prev true
      change t.readReg64 .x14 = _ at real
      change t.readReg64 .x14 + 48#64 = _ at imag
      rw [outputMemory, prev.memory, imag, real, limb false, limb true]
      rfl
    · change t.readReg64 .x13 + 8#64 = _
      rw [prev.source, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · change t.readReg64 .x14 + 8#64 = _
      rw [prev.destination, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · change t.readReg64 .x16 - 1#64 = _
      rw [prev.counter]
      have index : 6 - n = 6 - (n + 1) + 1 := by omega
      rw [index, BitVec.ofNat_add]
      bv_omega
    · change (if t.readReg64 .x16 = 1#64 then t.pc + 40#64 else t.pc) = _
      rw [prev.counter, prev.pc, if_neg (by omega : n ≠ 6)]
      have last : BitVec.ofNat 64 (6 - n) = 1#64 ↔ n + 1 = 6 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        change 6 - n = 1 ↔ n + 1 = 6
        omega
      by_cases stop : n + 1 = 6
      · rw [if_pos (last.mpr stop), if_pos stop]
      · rw [if_neg (fun h => stop (last.mp h)), if_neg stop]

end Crypto.BlsFp2Sqrt.ARM64
