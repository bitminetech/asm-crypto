import Proofs.ARM64.SHALoopControl

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.ARM64.Imported (memoryBlock)

def compressBlocks (m : Arm64.Memory) (ptr : BitVec 64) (h : Spec.State) : Nat → Spec.State
  | 0 => h
  | n + 1 => compressBlocks m (ptr + 64) (Spec.compression (memoryBlock m ptr) h) n

structure LoopDone (base : BitVec 64) (s out : Arm64.State) (n : Nat) (h : Spec.State) : Prop where
  pc : out.pc = base + 0x268
  live : out.status = .Running
  mem : out.mem = s.mem
  stack : out.sp = s.sp
  phase : out.readReg64 .x6 = s.readReg64 .x6
  pool : out.readReg64 .x4 = s.readReg64 .x4
  stableGpr : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x10 → out.readReg64 r = s.readReg64 r
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  digest : (out.readVReg128 0, out.readVReg128 1) =
      pack (compressBlocks s.mem (s.readReg64 .x2) h n).words

set_option maxRecDepth 8192 in
theorem compression_loop (base : BitVec 64) (s : Arm64.State) (n : Nat) (h : Spec.State)
    (small : n < 2 ^ 64) (code : (program base).CodeLoaded s.mem)
    (pc : s.pc = base + 0x90) (live : s.status = .Running)
    (count : s.readReg64 .x3 = BitVec.ofNat 64 n)
    (pool : s.readReg64 .x4 = base + 0x2a0)
    (reads : ∀ j, j < n → s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true)
    (working : (s.readVReg128 0, s.readVReg128 1) = pack h.words) :
    ∃ out, Arm64.Steps (program base) s out ∧ LoopDone base s out n h := by
  induction n generalizing s h with
  | zero =>
    simpa only [count, BitVec.ofNat_eq_ofNat, if_pos rfl] using
      (show ∃ out, Arm64.Steps (program base) s out ∧ LoopDone base s out 0 h from
        ⟨s.setPC (base + 0x268), by
          have gate := block_gate_loaded base s code live pc
          rw [count] at gate
          exact gate,
          ⟨rfl, live, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, working⟩⟩)
  | succ n ih =>
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      intro bad
      have eq := congrArg BitVec.toNat (count.symm.trans bad)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at eq
      change n + 1 = 0 at eq
      omega
    let a := s.setPC (base + 0x94)
    have gate := block_gate_loaded base s code live pc
    rw [if_neg nonzero] at gate
    have read : a.mem.canRead (a.readReg64 .x2) 64 = true := by simpa [a] using reads 0 (by omega)
    obtain ⟨b, tr, observed, bp, bl, bm, bd⟩ :=
      compression_steps_observed base a h code rfl live pool read working
    have bCode : (program base).CodeLoaded b.mem := by rw [bm]; exact code
    let c := advanceState base b
    have next := advance_loaded base b bCode bl bp
    have bP := observed.keeps_gpr bl .x2 (by decide)
    have bPh := observed.keeps_gpr bl .x6 (by decide)
    have bK := observed.keeps_gpr bl .x4 (by decide)
    have bN := observed.keeps_gpr bl .x3 (by decide)
    have bS := observed.keeps_gpr bl .sp (by decide)
    have cP : c.readReg64 .x2 = s.readReg64 .x2 + 64 := by
      simp [c, advanceState, bP, a]
    have cN : c.readReg64 .x3 = BitVec.ofNat 64 n := by
      simp only [c, advanceState, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, if_pos rfl]
      change b.readReg64 .x3 - 1 = _
      rw [bN, show a.readReg64 .x3 = s.readReg64 .x3 from rfl, count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have cK : c.readReg64 .x4 = base + 0x2a0 := by simp [c, advanceState, bK, a, pool]
    have cReads (j : Nat) (hj : j < n) :
        c.mem.canRead (c.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true := by
      rw [cP, BitVec.add_assoc, show c.mem = b.mem from rfl, bm]
      change s.mem.canRead (s.readReg64 .x2 + (64#64 + BitVec.ofNat 64 (64 * j))) 64 = true
      rw [BitVec.add_comm (64#64)]
      exact (by simpa only [Nat.mul_succ, BitVec.ofNat_add] using reads (j + 1) (by omega))
    let state := Spec.compression (memoryBlock s.mem (s.readReg64 .x2)) h
    have cDigest : (c.readVReg128 0, c.readVReg128 1) = pack state.words := bd
    obtain ⟨out, rest, done_⟩ := ih c state (by omega) bCode rfl bl cN cK cReads cDigest
    refine ⟨out, chain gate (chain observed.steps (chain next rest)), ?_⟩
    refine ⟨done_.pc, done_.live, done_.mem.trans bm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact done_.stack.trans bS
    · exact done_.phase.trans bPh
    · exact done_.pool.trans bK
    · intro r r2 r3 r10
      refine (done_.stableGpr r r2 r3 r10).trans (?_ : c.readReg64 r = s.readReg64 r)
      have ns := observed.keeps_gpr bl r r10
      cases r with
      | sp | xzr => exact ns
      | gpr i =>
        have h2 : i ≠ 2#5 := fun h => r2 (congrArg Arm64.Reg.gpr h)
        have h3 : i ≠ 3#5 := fun h => r3 (congrArg Arm64.Reg.gpr h)
        simpa [c, a, advanceState, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
          Arm64.RegFile.read, Arm64.RegFile.write, h2, h3] using ns
    · exact done_.fpStatus.trans (observed.keeps_fp_status bl)
    · exact done_.vectors.trans (observed.keeps_d8_d15 bl)
    · exact done_.threadPointer.trans (observed.keeps_thread_pointer bl)
    · rw [done_.digest, cP, show c.mem = b.mem from rfl, bm]
      rfl

end Crypto.ARM64.SHA
