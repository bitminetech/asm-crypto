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
    ∃ out, ObservedExecution base s out ∧ LoopDone base s out n h := by
  induction n generalizing s h with
  | zero =>
    simpa only [count, BitVec.ofNat_eq_ofNat, if_pos rfl] using
      (show ∃ out, ObservedExecution base s out ∧ LoopDone base s out 0 h from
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
    refine ⟨out, chain gate (chain observed.execution (chain next rest)), ?_⟩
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


structure LoopEntry (base : BitVec 64) (s : Arm64.State) (n : Nat) (h : Spec.State) : Prop where
  small : n < 2^64
  code : (program base).CodeLoaded s.mem
  pc : s.pc = base + 0x90
  live : s.status = .Running
  count : s.readReg64 .x3 = BitVec.ofNat 64 n
  pool : s.readReg64 .x4 = base + 0x2a0
  reads : ∀ j, j < n → s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (64*j)) 64 = true
  working : (s.readVReg128 0,s.readVReg128 1) = pack h.words

private structure Iteration (base : BitVec 64) (s b : Arm64.State) (n : Nat) (h : Spec.State)
    (trace : List Crypto.ARM64.Imported.InstructionObservation) : Prop where
  observed : ObservedCompression base (s.setPC (base + 0x94)) b trace
  pc : b.pc = base + 0x25c
  live : b.status = .Running
  code : (program base).CodeLoaded b.mem
  mem : b.mem = s.mem
  stack : b.sp = s.sp
  nextSource : (advanceState base b).readReg64 .x2 = s.readReg64 .x2 + 64
  ready : LoopEntry base (advanceState base b) n (Spec.compression (memoryBlock s.mem (s.readReg64 .x2)) h)

private theorem compression_iteration {base s n h} (entry : LoopEntry base s (n+1) h) :
    ∃ b trace, Iteration base s b n h trace := by
  obtain ⟨small,code,_,live,count,pool,reads,working⟩ := entry
  let a := s.setPC (base + 0x94)
  have read : a.mem.canRead (a.readReg64 .x2) 64 = true := by simpa [a] using reads 0 (by omega)
  obtain ⟨b, tr, observed, bp, bl, bm, bd⟩ :=
    compression_steps_observed base a h code rfl live pool read working
  have bCode : (program base).CodeLoaded b.mem := by rw [bm]; exact code
  let c := advanceState base b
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
  exact ⟨b,tr,observed,bp,bl,bCode,bm,bS,cP,⟨by omega,bCode,rfl,bl,cN,cK,cReads,cDigest⟩⟩

private theorem loop_done_after {base s b out n h trace}
    (step : Iteration base s b n h trace)
    (done_ : LoopDone base (advanceState base b) out n (Spec.compression (memoryBlock s.mem (s.readReg64 .x2)) h)) :
    LoopDone base s out (n+1) h := by
  have observed := step.observed
  have bl := step.live
  have bPh := observed.keeps_gpr bl .x6 (by decide)
  have bK := observed.keeps_gpr bl .x4 (by decide)
  refine ⟨done_.pc, done_.live, done_.mem.trans step.mem, done_.stack.trans step.stack,
    done_.phase.trans bPh, done_.pool.trans bK, ?_, ?_, ?_, ?_, ?_⟩
  · intro r r2 r3 r10
    refine (done_.stableGpr r r2 r3 r10).trans (?_ : (advanceState base b).readReg64 r = s.readReg64 r)
    have ns := observed.keeps_gpr bl r r10
    cases r with
    | sp | xzr => exact ns
    | gpr i =>
      have h2 : i ≠ 2#5 := fun eq => r2 (congrArg Arm64.Reg.gpr eq)
      have h3 : i ≠ 3#5 := fun eq => r3 (congrArg Arm64.Reg.gpr eq)
      simpa [advanceState, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, h2, h3] using ns
  · exact done_.fpStatus.trans (observed.keeps_fp_status bl)
  · exact done_.vectors.trans (observed.keeps_d8_d15 bl)
  · exact done_.threadPointer.trans (observed.keeps_thread_pointer bl)
  · rw [done_.digest, step.nextSource, show (advanceState base b).mem = b.mem from rfl, step.mem]
    rfl

set_option maxRecDepth 8192 in
theorem compression_loop_paired {base s t n h k}
    (entry : LoopEntry base s n h) (entry' : LoopEntry base t n k)
    (sp : s.sp = t.sp) (source : s.readReg64 .x2 = t.readReg64 .x2) :
    ∃ out other, PairedExecution base s t out other ∧ LoopDone base s out n h ∧ LoopDone base t other n k := by
  induction n generalizing s t h k with
  | zero =>
    have equalCount := entry.count.trans entry'.count.symm
    have gate := block_gate_paired entry.code entry'.code entry.live entry'.live entry.pc entry'.pc sp equalCount
    rw [entry.count,if_pos rfl] at gate
    exact ⟨_,_,gate,
      ⟨rfl,entry.live,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl,rfl,fun _ _ _ => rfl,rfl,entry.working⟩,
      ⟨rfl,entry'.live,rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl,rfl,fun _ _ _ => rfl,rfl,entry'.working⟩⟩
  | succ n ih =>
    have equalCount := entry.count.trans entry'.count.symm
    have gate := block_gate_paired entry.code entry'.code entry.live entry'.live entry.pc entry'.pc sp equalCount
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      intro bad
      have eq := congrArg BitVec.toNat (entry.count.symm.trans bad)
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt entry.small] at eq
      change n+1 = 0 at eq
      omega
    rw [if_neg nonzero] at gate
    obtain ⟨b,tr,l⟩ := compression_iteration entry
    obtain ⟨c,tr',r⟩ := compression_iteration entry'
    have rounds := compression_paired l.observed r.observed l.live r.live rfl sp source (entry.pool.trans entry'.pool.symm)
    have nextSP : b.sp = c.sp := l.stack.trans (sp.trans r.stack.symm)
    have advances := advance_paired l.code r.code l.live r.live l.pc r.pc nextSP
    obtain ⟨out,other,rest,doneL,doneR⟩ := ih l.ready r.ready nextSP (by rw [l.nextSource,r.nextSource,source])
    exact ⟨out,other,gate.append (rounds.append (advances.append rest)),
      loop_done_after l doneL,loop_done_after r doneR⟩

end Crypto.ARM64.SHA
